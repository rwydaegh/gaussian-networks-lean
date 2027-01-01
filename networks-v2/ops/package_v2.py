"""Create a local ZIP from the verified Networks V2 snapshot."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tempfile
from zipfile import ZIP_DEFLATED, BadZipFile, ZipFile, ZipInfo


BASE = Path(__file__).resolve().parents[2]
ROOT = Path("networks-v2")
LEAN = ROOT / "lean"
VERIFY = ROOT / "ops/verify"
RECEIPTS = ROOT / "receipts/v2"
SNAPSHOT = RECEIPTS / "snapshot"
VENDOR = ROOT / "vendor/bcs"
PORT = Path("computability/lean/port")
DEFAULT_ZIP = BASE / ROOT / "networks-v2.zip"
DOCS = [ROOT / f for f in ("README.md", "PAPER.md", "STATEMENTS.md")]
PROJECTS = {"Letters": Path("lean"), "Six": Path("six/lean"),
            "Capacity": PORT.parent, "Networks": LEAN}
PORT_ROOTS = {"Advance", "LinearTest", "Recovery", "UniformProof"}
CONFIG = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
EXECUTABLE = {LEAN / "verify.sh", LEAN / "replay.sh"}
CHECKER_FILES = {"src/Check.lean": LEAN / "Check.lean",
                 "replay/audit.py": LEAN / "audit.py",
                 "replay/replay.py": VERIFY / "replay.py",
                 "clean-build.py": VERIFY / "wave_build.py"}
SNAPSHOT_FILES = (
    "build.json", "export.sha256", "export.time", "inventory.txt", "lean4lean.time", "lean4lean.txt",
    "local-objects.json", "paranoid.time", "paranoid.txt", "preparation.json", "rebuild.json",
    "sources.json", "status.json", "summary.json", "tools.json", "umbrella.txt", "verification-inputs.json",
    "default-replay.py", "retry.py", "checker-attempts.json", "default-lean4lean.txt",
    "default-lean4lean.err", "default-lean4lean.time", "fuel.json",
)
LOCAL_FILES = (
    "local-lean4lean.time", "local-lean4lean.txt", "local-paranoid.time", "local-paranoid.txt",
    "local-summary.json", "local-tools.json",
)
FIXED_FILES = {
    *DOCS, *EXECUTABLE, *CHECKER_FILES.values(),
    *(ROOT / "ops" / f for f in ("package_v2.py", "qa/archive_v2.py", "statements.py")),
    *(VERIFY / f for f in ("README.md", "build.py", "run.py", "pinned.py", "prepare_bcs.py",
                           "bcs.tsv", "external.tsv")),
    PORT / "prepare.py", PORT / "changes.json", RECEIPTS / "status.json", RECEIPTS / "interface.json",
    *(SNAPSHOT / f for f in SNAPSHOT_FILES),
    *(project / f for project in (*PROJECTS.values(), PORT) for f in CONFIG),
}
HEX256 = re.compile(r"[0-9a-f]{64}")
PRIVATE_TEXT = re.compile(
    rb"(?:(?<![\w/])/(?:home|workspace|tmp)/[A-Za-z0-9._-]+|"
    rb"-----BEGIN (?:[A-Z]+ )*PRIVATE KEY-----|https?://[^/\s<>]+:[^/\s<>]+@)"
)

# Use the same lock hashes as the checkout verifier.
sys.path.insert(0, str(BASE / VERIFY))
from pinned import EXTERNAL_HASH, MANIFEST_HASH, REVISION


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def read_file(base, path):
    full = base / path
    require(full.resolve() == full and full.is_file(), f"Missing or symlinked file {path}")
    return full.read_bytes()


def source_name(text):
    path = PurePosixPath(text)
    require(path.as_posix() == text and not path.is_absolute()
            and all(part not in {"..", "."} for part in path.parts)
            and "\\" not in text and path.suffix == ".lean", f"Invalid source label {text!r}")
    return Path(path)


def pinned_sources(entries):
    pins = {}
    for filename, hash_value, directory in (("bcs.tsv", MANIFEST_HASH, "halting-lcs"),
                                             ("external.tsv", EXTERNAL_HASH, "dependencies")):
        data = entries[VERIFY / filename]
        require(digest(data) == hash_value, f"Unexpected BCS pin manifest {filename}")
        for line in data.decode().splitlines():
            name, expected, label = line.split("\t")
            path = source_name(label)
            require(path.parts[0] == directory and HEX256.fullmatch(expected) and name not in pins,
                    f"Invalid BCS pin for {name}")
            pins[name] = (VENDOR / path, expected)
    return pins


def release_sources(base, sources, entries):
    """Verify tracked inputs and the lock entries for separately prepared inputs."""
    omitted = {}
    pins = pinned_sources(entries)
    port = json.loads(entries[PORT / "changes.json"])
    for name, row in sources.items():
        require(all(p.isidentifier() for p in name.split(".")), f"Invalid module name {name!r}")
        module = Path(*name.split(".")).with_suffix(".lean")
        path = source_name(row["source"])
        expected = row["sha256"]
        require(HEX256.fullmatch(expected), f"Invalid source digest for {name}")
        require(all(dep in sources for dep in row["dependencies"]), f"Incomplete dependency list for {name}")
        if name in pins:
            require((path, expected) == pins[name] and row.get("bcs_revision") == REVISION,
                    f"BCS lock disagrees with snapshot for {name}")
            omitted[path] = expected
        elif name.partition(".")[0] in PORT_ROOTS:
            require(path == PORT / "source" / module and port[module.as_posix()][1] == expected,
                    f"LIN port lock disagrees with snapshot for {name}")
            omitted[path] = expected
        else:
            declared = PROJECTS[name.partition(".")[0]] / module
            require(path == declared or (name == "Networks" and path == Path("Networks.lean")),
                    f"Unexpected source label {path} for {name}")
            data = read_file(base, declared)
            require(digest(data) == expected, f"Live source differs from snapshot for {name}")
            entries[declared] = data
    return omitted


def check_receipts(entries, sources, networks, status):
    def receipt(name):
        return json.loads(entries[SNAPSHOT / name])

    require(status == json.loads(entries[RECEIPTS / "status.json"]), "V2 status copies differ")
    require(status.get("matched_source_tree_at_publication") is True and status.get("subset") is False
            and status.get("remote_replay") == "passed", "A complete matching V2 replay is required")
    require(set(status["modules"]) == networks and status["requested_modules"] == len(networks)
            and status["included_modules"] == len(networks), "Incomplete Networks evidence")
    build = receipt("build.json")
    require(build.keys() == sources.keys(), "Build and source manifest module sets differ")
    for name, row in sources.items():
        result = build[name]
        require(result.get("status") == "ok" and all(result[k] == row[k] for k in ("sha256", "dependencies", "source")),
                f"Snapshot differs from build receipt for {name}")
        if name in networks:
            module = status["modules"][name]
            require(module["sha256"] == row["sha256"] and module["dependencies"] == row["dependencies"],
                    f"Snapshot differs from status for {name}")

    rebuild = receipt("rebuild.json")
    summary = receipt("summary.json")
    comparison = json.loads(entries[RECEIPTS / "interface.json"])
    require(comparison["matched"] is True and comparison["interface"]["inherited_interface_match"] is True
            and comparison["interface"]["inventory_sha256"] == rebuild["inventory_sha256"]
            and comparison["sources"]["umbrella_matches_live"] is True,
            "The inherited-interface audit does not match the final inventory")
    source_digest = digest(entries[SNAPSHOT / "sources.json"])
    proof_hash = summary["sha256"]
    require(HEX256.fullmatch(proof_hash) and proof_hash == status["export_sha256"] == rebuild["export_sha256"]
            and entries[SNAPSHOT / "export.sha256"].decode().strip() == f"{proof_hash}  proof.ndjson",
            "Export digests differ")
    require(rebuild["independent_source_builds"] == len(rebuild["runs"]) == 2
            and rebuild["source_manifest_sha256"] == source_digest
            and rebuild["inventory_sha256"] == digest(entries[SNAPSHOT / "inventory.txt"]),
            "Rebuild receipt differs from the frozen files")
    attempts = receipt("checker-attempts.json")
    fuel = receipt("fuel.json")
    options = ["--config:" + k + "=" + str(v) for k, v in fuel.items()]
    require(fuel == summary["lean4lean_fuel"] and len(fuel) == 6 and
            all(v == 100_000_000 for v in fuel.values()) and
            attempts["retry_invocation"] == ["lean4lean", *options, "--import", "proof.ndjson"],
            "Replay arguments differ from the stock checker receipt")
    originals = attempts["original_attempts"]
    retries = rebuild["lean4lean_retries"]
    require(len(originals) == len(retries) == 2 and
            originals[0]["default_time"] == entries[SNAPSHOT / "default-lean4lean.time"].decode().strip() and
            originals[0]["default_error"] == entries[SNAPSHOT / "default-lean4lean.err"].decode().strip() and
            retries[0]["original_log_sha256"] == digest(entries[SNAPSHOT / "default-lean4lean.txt"]),
            "Default-limit evidence differs from the original run")
    for initial, retried, run in zip(originals, retries, rebuild["runs"]):
        require(initial["default_replay_sha256"] == retried["original_replay_sha256"] ==
                digest(entries[SNAPSHOT / "default-replay.py"]) and
                initial["retry_sha256"] == retried["retry_script_sha256"] ==
                digest(entries[SNAPSHOT / "retry.py"]) and
                initial["export_sha256"] == proof_hash and
                initial["default_error"] == retried["original_error"] and
                initial["default_time"] == retried["original_time"] and
                initial["stock_lean4lean_sha256"] == receipt("tools.json")["lean4lean"] and
                initial["reference_time"] == run["replay/paranoid.time"] and
                initial["reference_result"] == retried["original_reference"] ==
                "Lean default kernel accepts the solution" and retried["increased_fuel"] == fuel,
                "Checker retry changed the proof, checker or reference result")
    for name in ("export.time", "lean4lean.time", "paranoid.time"):
        require(rebuild["runs"][0][f"replay/{name}"] == entries[SNAPSHOT / name].decode().strip()
                and all(re.fullmatch(r"elapsed_seconds=[0-9.]+ exit_status=0", run[f"replay/{name}"])
                        for run in rebuild["runs"]), f"Invalid independent build timing for {name}")
    preparations = receipt("preparation.json")
    require(len(preparations) == 2 and len({row["independent_preparation"] for row in preparations}) == 2
            and all(row["final_source_manifest_sha256"] == source_digest for row in preparations),
            "Preparation receipts differ from the frozen source manifest")
    hashes = {name: digest(entries[path]) for name, path in CHECKER_FILES.items()}
    verifier_inputs = {Path(name).name: h for name, h in hashes.items()}
    verifier_inputs["retry.py"] = digest(entries[SNAPSHOT / "retry.py"])
    require(hashes == rebuild["verifier_files"]
            and verifier_inputs == receipt("verification-inputs.json"),
            "Verification files differ from the frozen inputs")

    for prefix in ("", "local-") if status.get("local_replay") else ("",):
        paranoid = entries[SNAPSHOT / f"{prefix}paranoid.txt"].decode().strip()
        lean4lean = entries[SNAPSHOT / f"{prefix}lean4lean.txt"].decode().strip().splitlines()
        require(paranoid == "Lean default kernel accepts the solution" and lean4lean
                and lean4lean[-1] == f"checked {summary['lean4lean_declarations']} declarations",
                f"Missing checker acceptance for {prefix or 'remote'} replay")
        for checker in ("lean4lean", "paranoid"):
            timing = entries[SNAPSHOT / f"{prefix}{checker}.time"].decode().strip()
            require(re.fullmatch(r"elapsed_seconds=[0-9.]+ exit_status=0", timing),
                    f"Invalid timing for {prefix}{checker}")
    if status.get("local_replay"):
        require(status.get("local_inventory") is True and receipt("local-summary.json") == summary,
                "Local and remote export summaries differ")


def release_entries(base):
    sources_path = SNAPSHOT / "sources.json"
    status_path = SNAPSHOT / "status.json"
    entries = {path: read_file(base, path) for path in (sources_path, status_path)}
    sources = json.loads(entries[sources_path])
    status = json.loads(entries[status_path])
    needed = FIXED_FILES | ({SNAPSHOT / f for f in LOCAL_FILES} if status.get("local_replay") else set())
    entries.update({path: read_file(base, path) for path in sorted(needed - entries.keys())})
    omitted = release_sources(base, sources, entries)
    networks = {n for n in sources if n.startswith("Networks.")}
    live = {p.relative_to(base) for p in (base / LEAN / "Networks").rglob("*.lean")}
    covered = {LEAN / Path(*n.split(".")).with_suffix(".lean") for n in networks}
    require(networks and live == covered and set(sources["Networks"]["dependencies"]) == networks,
            "Snapshot does not cover the whole Networks source tree")
    umbrella = "".join(f"import {n}\n" for n in sorted(networks)).encode()
    require(entries[LEAN / "Networks.lean"] == umbrella == entries[SNAPSHOT / "umbrella.txt"],
            "Umbrella does not import the exact frozen modules")
    check_receipts(entries, sources, networks, status)
    for path, data in entries.items():
        # This source contains the patterns themselves.
        require(path == ROOT / "ops/package_v2.py" or not PRIVATE_TEXT.search(data),
                f"Machine-specific path or credential in {path}")
    return entries, omitted


def checksums(entries):
    return "".join(f"{digest(entries[path])}  {path.as_posix()}\n" for path in sorted(entries)).encode()


def write_zip(dest, entries):
    files = {**entries, Path("SHA256SUMS"): checksums(entries)}
    with tempfile.NamedTemporaryFile(dir=dest.parent, prefix=f".{dest.name}.", delete=False) as tmp:
        name = Path(tmp.name)
        try:
            with ZipFile(tmp, "w") as archive:
                for path, data in sorted(files.items()):
                    info = ZipInfo(path.as_posix(), (2026, 12, 31, 0, 0, 0))
                    info.create_system = 3
                    info.external_attr = (stat.S_IFREG | (0o755 if path in EXECUTABLE else 0o644)) << 16
                    archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=7)
            with ZipFile(name) as archive:
                require(archive.testzip() is None, "ZIP integrity check failed")
            os.replace(name, dest)
        finally:
            name.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_ZIP)
    args = parser.parse_args()
    try:
        require(args.output.suffix == ".zip" and not args.output.is_symlink(), "Output must be a ZIP file")
        entries, omitted = release_entries(BASE)
        write_zip(args.output, entries)
    except (OSError, ValueError, KeyError, BadZipFile) as error:
        parser.exit(1, f"{error}\n")
    print(f"{args.output.name}  {len(entries)} files  {digest(args.output.read_bytes())}")
    print(f"{len(omitted)} frozen dependency sources are restored from verified pins.")


if __name__ == "__main__":
    main()
