"""Remote-only compiler for a private frozen copy. Never reads the iteration build."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import subprocess as sp
import sys
import time

root = Path.cwd()
lib, src, logs = (root / d for d in ("lib", "src", "logs"))
logs.mkdir()
lib.mkdir()
graph = json.loads((root / "snapshot.json").read_text())
for name in graph:
    (lib / name.partition(".")[0]).mkdir(exist_ok=True)
assert Path(os.environ["LEAN_PATH"].split(":")[0]) == lib
options = ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
port = {"Advance", "LinearTest", "Recovery", "UniformProof"}
results = {}
seed = os.environ.get("NETWORKS_PREREQUISITES")
prior = {}
if seed:
    seed = Path(seed)
    prior = json.loads((seed/"manifest.json").read_text())
    if (seed/"clean-build.py").read_bytes() != (root/"clean-build.py").read_bytes():
        raise ValueError("Prerequisite builder changed")
tool = Path(shutil.which("lean"))
tool_hash = sha256(tool.read_bytes()).hexdigest()
(root/"lean.sha256").write_text(tool_hash+"\n")
if seed and (seed/"lean.sha256").read_text().strip() != tool_hash:
    raise ValueError("Prerequisite toolchain changed")



SIDECARS = (".olean.private", ".olean.server", ".ir", ".ir.sig")


def sidecars(obj):
    return {ext: sha256(obj.with_suffix(ext).read_bytes()).hexdigest()
            for ext in SIDECARS if obj.with_suffix(ext).is_file()}


def compile_module(name):
    rel = Path(*name.split(".")).with_suffix(".lean")
    obj = lib / rel.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    row = graph[name].copy()
    assert sha256((src / rel).read_bytes()).hexdigest() == row["sha256"]
    if any(results[dep]["status"] != "ok" for dep in row["dependencies"]):
        return dict(row, status="blocked")
    before = time.monotonic()
    log = logs / f"{name}.log"
    with log.open("wb") as stream:
        deps = sp.run(["lean", "--deps", rel], cwd=src, stdout=sp.PIPE, stderr=stream)
        if deps.returncode:
            return dict(row, status="bad-import")
        imports = []
        for line in deps.stdout.decode().splitlines():
            p = Path(line).resolve()
            if p.is_relative_to(lib):
                imports.append(".".join(p.relative_to(lib).with_suffix("").parts))
            if not p.is_file():
                stream.write(f"Missing dependency {p}\n".encode())
                return dict(row, status="missing")
        if set(imports) != set(row["dependencies"]):
            stream.write(f"Unexpected dependencies: {imports}\n".encode())
            return dict(row, status="graph-mismatch")
        opts = ["-s65536", "-DmaxHeartbeats=1000000"] if name.partition(".")[0] in port else options
        if "bcs_revision" in row:
            opts = row["compiler_options"]
        # Two independent prebuilds can finish the expensive LIN port before
        # freeze. A frozen build rechecks every source, import and object.
        old = prior.get(name)
        if (old and name.partition(".")[0] != "Networks" and old["status"] == "ok" and
                old.get("options") == opts and old.get("sha256") == row["sha256"] and
                old.get("key") == row.get("key") and old["dependencies"] == row["dependencies"] and
                all(results[d].get("prebuilt") for d in row["dependencies"])):
            previous = seed/"lib"/rel.with_suffix(".olean")
            if sidecars(previous) != old["sidecars"]:
                raise ValueError(f"Prerequisite sidecar changed: {name}")
            for ext in SIDECARS:
                if ext in old["sidecars"]:
                    shutil.copyfile(previous.with_suffix(ext), obj.with_suffix(ext))
            shutil.copyfile(previous, obj)
            if sha256(obj.read_bytes()).hexdigest() != old["object_sha256"] or sidecars(obj) != old["sidecars"]:
                raise ValueError(f"Prerequisite changed: {name}")
            return dict(row, status="ok", options=opts, prebuilt=True,
                        object_sha256=old["object_sha256"], sidecars=old["sidecars"], seconds=old["seconds"])
        rc = sp.run(["lean", "-j1", *opts, "-o", obj, rel], cwd=src,
                    stdout=stream, stderr=sp.STDOUT).returncode
    row.update(options=opts, seconds=round(time.monotonic()-before, 2), status="failed" if rc else "ok")
    if not rc:
        row.update(object_sha256=sha256(obj.read_bytes()).hexdigest(), sidecars=sidecars(obj))
    return row


sorter = TopologicalSorter({name: row["dependencies"] for name, row in graph.items()})
sorter.prepare()
with ThreadPoolExecutor(int(os.environ.get("NETWORKS_BUILD_JOBS", "15"))) as pool:
    jobs = {}
    while sorter.is_active():
        for name in sorter.get_ready():
            jobs[pool.submit(compile_module, name)] = name
        for future in wait(jobs, return_when=FIRST_COMPLETED).done:
            name = jobs.pop(future)
            results[name] = future.result()
            print(results[name]["status"], name, flush=True)
            sorter.done(name)
(root / "manifest.json").write_text(json.dumps(results, sort_keys=True, indent=2))
if any(r["status"] != "ok" for r in results.values()):
    good = sorted(k for k in results if k.startswith("Networks.") and results[k]["status"] == "ok")
    if not good:
        sys.exit("No clean modules")
    # Keep the original umbrella and its diagnostics. Label a partial result explicitly.
    umbrella = src / "Networks.lean"
    umbrella.rename(root / "requested.lean")
    umbrella.write_text("".join(f"import {name}\n" for name in good))
    graph["Networks"] = dict(sha256=sha256(umbrella.read_bytes()).hexdigest(), dependencies=good)
    partial = compile_module("Networks")
    (root / "subset.json").write_text(json.dumps(partial, indent=2))
    if partial["status"] != "ok":
        sys.exit("Subset umbrella failed")
    print("SUBSET", *good, flush=True)
    sys.exit(3)
print("COMPLETE", flush=True)
