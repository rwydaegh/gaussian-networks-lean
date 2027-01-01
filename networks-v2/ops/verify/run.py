"""Compile Networks and all local imports in a private directory, then replay."""
import argparse
from datetime import datetime, timezone
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from build import BASE, LEAN, PROJECTS, PORT, Build, digest, save, source_path, sidecars
from replay import replay

HERE = Path(__file__).resolve().parent
RECEIPTS = LEAN.parent / "receipts/replay"
LOCAL_RECEIPTS = LEAN.parent / "receipts/local"
CONFIG = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")


def files():
    return {".".join(p.relative_to(LEAN).with_suffix("").parts): p
            for p in sorted((LEAN/"Networks").rglob("*.lean"))}


def umbrella(modules):
    return "".join(f"import {n}\n" for n in sorted(modules))


def packages(work, tools):
    """Reuse only version-checked third-party caches, never local proof objects."""
    pinned = [p for p in json.loads((LEAN/"lake-manifest.json").read_text())["packages"]
              if p["type"] == "git"]
    caches = [LEAN/".lake/packages", BASE/"lean/.lake/packages", work/"cache/.lake/packages"]

    def paths(root):
        return [(root/p["name"]/".lake/build/lib/lean").resolve() for p in reversed(pinned)]

    root = next((p for p in caches if (p/"mathlib/.lake/build/lib/lean/Mathlib.olean").is_file()), None)
    if root is None:
        cache = work / "cache"
        cache.mkdir(exist_ok=True)
        for config in CONFIG:
            shutil.copyfile(BASE/"lean"/config, cache/config)
        subprocess.run([tools/"lake", "exe", "cache", "get"], cwd=cache, check=True)
        root = cache/".lake/packages"
    for package in pinned:
        path = root/package["name"]
        rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        if rev != package["rev"]:
            raise ValueError(f"{path} at {rev}, expected {package['rev']}")
    return paths(root)


def timestamp():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def prepare_port(archive=None):
    """Materialize the pinned port only for a project that imports it."""
    prepare = PORT.parent / "prepare.py"
    if not prepare.is_file():
        raise ValueError(f"Missing pinned LIN port preparation script {prepare}")
    expected = json.loads((PORT.parent/"changes.json").read_text())
    if not all((PORT/p).is_file() for p in expected):
        options = ["--archive", archive] if archive else []
        subprocess.run([sys.executable, prepare, *options], check=True)
    subprocess.run([sys.executable, prepare, "--verify"], check=True)


def inputs():
    paths = [LEAN/p for p in ("verify.sh", "replay.sh", "audit.py", "Check.lean")]
    paths.extend(HERE/p for p in ("run.py", "build.py", "replay.py", "pinned.py", "prepare_bcs.py", "bcs.tsv", "external.tsv"))
    if (PORT.parent/"prepare.py").is_file():
        paths.extend(PORT.parent/p for p in ("prepare.py","changes.json"))
    for package in set(PROJECTS.values()):
        root = package.parent if package == PORT else package
        paths.extend(root/p for p in CONFIG)
    return {str(p.relative_to(BASE)): digest(p) for p in sorted(paths)}


def verify(work, opts):
    modules = files()
    if not modules:
        raise ValueError("No Networks modules")
    if opts.refresh:
        (LEAN/"Networks.lean").write_text(umbrella(modules))
    if (LEAN/"Networks.lean").read_text() != umbrella(modules):
        raise ValueError("Networks.lean does not import exactly the source tree. Run ./verify.sh --refresh")
    if opts.lin_archive or (LEAN.parent/"receipts/v2/snapshot/sources.json").is_file() or any(
            "import Capacity.LIN" in p.read_text() for p in modules.values()):
        prepare_port(opts.lin_archive)
    control = inputs()
    tools = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip())/"bin"
    version = subprocess.check_output([tools/"lean", "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        raise ValueError(version)
    toolhash = {t: digest(tools/t) for t in ("lean", "leanexport", "lean4lean", "leanchecker-paranoid")}
    build = Build(work, tools, packages(work, tools))
    state = {"stage": "building", "origin": "local", "started_utc": timestamp(), "modules": {
        n: dict(sha256=digest(p), build="pending", replay="pending") for n, p in modules.items()}}
    result = state["modules"]
    report = LOCAL_RECEIPTS if not opts.private else work/"receipts"
    report.mkdir(parents=True, exist_ok=True)
    (report/"PASS").unlink(missing_ok=True)

    def publish(stage):
        state.update(stage=stage, updated_utc=timestamp())
        save(report/"status.json", state)

    def record(rows):
        for name, row in result.items():
            owned = [r for r in rows.values() if r["module"] == name]
            logical = [r for r in owned if not r["unsafe"] and not r["partial"]]
            row.update(declarations=len(logical), compiler_helpers=len(owned)-len(logical),
                       theorems=sum(r["kind"] == "thm" for r in logical),
                       axioms=sorted({ax for r in owned for ax in r["axioms"]}))
        publish("inventory")

    def unchanged():
        if files() != modules or inputs() != control:
            raise ValueError("Module list or verification inputs changed")
        for name, entry in build.index.items():
            if digest(source_path(name)) != entry["sha256"]:
                raise ValueError(f"Changed during verification: {name}")
            obj = build.lib.joinpath(*name.split(".")).with_suffix(".olean")
            if digest(obj) != entry["object_sha256"] or sidecars(obj) != entry["sidecars"]:
                raise ValueError(f"Object changed during verification: {name}")
        if any(digest(tools/t) != h for t, h in toolhash.items()):
            raise ValueError("Toolchain changed during replay")

    publish("building")
    try:
        for name, row in result.items():
            row["build"] = "running"
            publish("building")
            try:
                entry = build.build(name)
                row.update(build="passed", sha256=entry["sha256"], dependency_key=entry["key"],
                           dependencies=entry["dependencies"], remote_dependency_key=entry["source_key"])
            except Exception:
                row["build"] = "failed"
                raise
            publish("building")
        build.build("Networks")
        unchanged()
        (report/"lean-version.txt").write_text(version+"\n")
        save(report/"tools.json", toolhash)
        save(report/"inputs.json", control)
        save(report/"build.json", build.index)
        if opts.build_only:
            publish("built")
            return
        shutil.copyfile(LEAN/"Check.lean", build.src/"Check.lean")
        os.chdir(build.src)
        os.environ.update(build.env)
        out = work/"replay"
        summary = replay(out, progress=publish, on_inventory=record, export_only=opts.export_only)
        unchanged()
        if summary["sha256"] != opts.expect and opts.expect:
            raise ValueError(f"Export digest {summary['sha256']} differs from {opts.expect}")
        files_to_copy = ["audit.json", "export.sha256", "export.time", "inventory.txt", "inventory.time"]
        if not opts.export_only:
            files_to_copy.extend(["summary.json", "lean4lean.txt", "lean4lean.time",
                                  "paranoid.txt", "paranoid.time"])
        for f in files_to_copy:
            shutil.copyfile(out/f, report/f)
        state.update(export_sha256=summary["sha256"])
        if opts.export_only:
            publish("exported")
            return
        for row in result.values():
            row.update(replay="passed")
        publish("passed")
        shutil.copyfile(out/"PASS", report/"PASS")
        print(json.dumps(summary, indent=2))
    except BaseException:
        state["failed_stage"] = state["stage"]
        publish("failed")
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true", help="Regenerate all-module Networks.lean")
    parser.add_argument("--resume", type=Path, help="Reuse hash-checked outputs of a private local build")
    parser.add_argument("--private", action="store_true", help="Keep receipts in the private directory")
    parser.add_argument("--lin-archive", type=Path, help="Local archive of the pinned LIN-MIP-RE sources")
    parser.add_argument("--expect", help="Require a specific export SHA256, e.g. from another build")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--build-only", action="store_true")
    group.add_argument("--export-only", action="store_true")
    args = parser.parse_args()
    if args.build_only and args.expect:
        parser.error("--expect requires an export")
    work = args.resume.resolve() if args.resume else Path(tempfile.mkdtemp(prefix="networks-verify."))
    if not work.is_dir() or work.stat().st_uid != os.getuid() or work.stat().st_mode & 0o077:
        raise ValueError("A private user-owned build directory is required")
    print(f"Private build at {work}", flush=True)
    LOCAL_RECEIPTS.mkdir(parents=True, exist_ok=True)
    with (work/"lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if not args.private:
            handle = os.open(LOCAL_RECEIPTS, os.O_DIRECTORY)
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        verify(work, args)


if __name__ == "__main__":
    main()

