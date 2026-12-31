"""Publish a frozen remote replay separately from evidence of local checking."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil

from build import BASE, LEAN, save
from replay import digest, inventory
from run import RECEIPTS, files, timestamp


def publish(folder, work):
    data = json.loads((folder/"remote-receipts.json").read_text())
    manifest = json.loads(data["manifest.json"])
    snapshot = json.loads((folder.parent/"snapshot.json").read_text())
    if set(manifest) != set(snapshot):
        raise ValueError("Unexpected remote module set")
    for n, row in snapshot.items():
        remote = manifest[n]
        if (row["sha256"] != remote["sha256"] or row["dependencies"] != remote["dependencies"] or
                digest((folder.parent/"src").joinpath(*n.split(".")).with_suffix(".lean")) != row["sha256"]):
            raise ValueError(f"Unmatched source or dependencies for {n}")
    subset = "subset.json" in data
    root = json.loads(data["subset.json"]) if subset else manifest["Networks"]
    included = sorted(n for n, row in manifest.items() if n.startswith("Networks.") and row["status"] == "ok")
    if root["status"] != "ok" or sorted(root["dependencies"]) != included:
        raise ValueError("Incorrect umbrella module")
    umbrella = "".join(f"import {n}\n" for n in included)
    if sha256(umbrella.encode()).hexdigest() != root["sha256"]:
        raise ValueError("Umbrella hash mismatch")
    receipts = {k.removeprefix(folder.name+"/"): v for k,v in data.items() if k.startswith(folder.name+"/")}
    summary = json.loads(receipts["summary.json"])
    h = summary["sha256"]
    if (receipts["PASS"].strip() != f"Both kernels accepted {h}" or
            receipts["paranoid.txt"].strip() != "Lean default kernel accepts the solution" or
            receipts["lean4lean.txt"].strip().splitlines()[-1] != f"checked {summary['lean4lean_declarations']} declarations" or
            not re.fullmatch("[0-9a-f]{64}", h)):
        raise ValueError("Invalid kernel receipt")
    records = inventory(receipts["inventory.txt"].splitlines(), ["Networks", *included])
    local = folder/"local"
    locally_audited = (local/"audit.json").is_file()
    if locally_audited:
        if json.loads((local/"audit.json").read_text()) != json.loads(receipts["audit.json"]):
            raise ValueError("Local export audit mismatch")
    replayed = (local/"PASS").is_file()
    if replayed and (json.loads((local/"summary.json").read_text()) != summary or not locally_audited):
        raise ValueError("Mismatched local checks")
    modules = {}
    local_keys = {}
    local_objects = {}

    def local_key(n):
        if n in local_keys:
            return local_keys[n]
        stamp = work/"stamps"/(n+".json")
        if not stamp.is_file():
            return None
        row = json.loads(stamp.read_text())
        src = (work/"sources").joinpath(*n.split(".")).with_suffix(".lean")
        obj = (work/"lib").joinpath(*n.split(".")).with_suffix(".olean")
        if digest(src) != row["sha256"] or digest(obj) != row["object_sha256"]:
            return None
        deps = [local_key(d) for d in row["dependencies"]]
        if None in deps:
            return None
        key = sha256(json.dumps([n,src.read_text(),deps]).encode()).hexdigest()
        local_keys[n] = key
        if key == snapshot.get(n, {}).get("key"):
            local_objects[n] = dict(source_sha256=row["sha256"], object_sha256=row["object_sha256"],
                                    identical_object=row["object_sha256"] == manifest[n].get("object_sha256"))
        return key

    for n, entry in sorted(snapshot.items()):
        if not n.startswith("Networks."):
            continue
        row = dict(sha256=entry["sha256"], remote_dependency_key=entry["key"],
                   dependencies=entry["dependencies"], remote_build=manifest[n]["status"],
                   build="passed" if work and local_key(n) == entry["key"] else "pending",
                   replay="pending")
        if n in included:
            owned = [r for r in records.values() if r["module"] == n]
            logical = [r for r in owned if not r["unsafe"] and not r["partial"]]
            row.update(declarations=len(logical), compiler_helpers=len(owned)-len(logical),
                       theorems=sum(r["kind"] == "thm" for r in logical),
                       axioms=sorted({ax for r in owned for ax in r["axioms"]}),
                       replay="passed" if replayed else "remote passed", export_sha256=h)
        modules[n] = row
    if sum(m.get("declarations",0) for m in modules.values()) != summary["roots"]:
        raise ValueError("Root count mismatch")
    out = RECEIPTS / "snapshot"
    out.mkdir(parents=True, exist_ok=True)
    for name in ("summary.json", "inventory.txt", "tools.json", "lean4lean.txt", "paranoid.txt",
                 "export.sha256", "export.time", "lean4lean.time", "paranoid.time"):
        (out/name).write_text(receipts[name])
    shutil.copyfile(folder.parent/"snapshot.json", out/"sources.json")
    save(out/"build.json", manifest)
    if work:
        for name in sorted(snapshot):
            if name != "Networks":
                local_key(name)
    verifier = {"Check.lean": folder/"Check.lean" if (folder/"Check.lean").is_file()
                else folder.parent/"src/Check.lean", "audit.py":folder/"audit.py",
                "replay.py":folder/"replay.py", "clean-build.py":folder.parent/"clean-build.py"}
    save(out/"verification-inputs.json", {n:digest(p) for n,p in verifier.items() if p.is_file()})
    (out/"umbrella.txt").write_text(umbrella)
    if replayed:
        if (local/"tools.json").is_file():
            shutil.copyfile(local/"tools.json", out/"local-tools.json")
        for name in ("summary.json", "lean4lean.txt", "paranoid.txt", "lean4lean.time", "paranoid.time"):
            shutil.copyfile(local/name, out/("local-"+name))
    else:
        for old in out.glob("local-*"):
            old.unlink()
    save(out/"local-objects.json", local_objects)
    live = files()
    live_umbrella = LEAN/"Networks.lean"
    matched = (set(modules) == set(live) and live_umbrella.is_file() and
               digest(live_umbrella) == snapshot["Networks"]["sha256"] and all(
                   (BASE/e["source"]).is_file() and digest(BASE/e["source"]) == e["sha256"]
                   for n,e in snapshot.items() if n != "Networks"))
    status = dict(stage="subset" if subset else "frozen snapshot", origin="remote", updated_utc=timestamp(),
                  matched_source_tree_at_publication=matched,
                  requested_modules=len(modules), included_modules=len(included),
                  modules=modules, remote_replay="passed", local_inventory=locally_audited,
                  local_replay=replayed, export_sha256=h, subset=subset)
    save(out/"status.json", status)
    save(RECEIPTS/"status.json", status)
    print(f"{len(included)}/{len(modules)} modules. Local inventory {locally_audited}. Local replay {replayed}.")


def finish_local(folder):
    """Attach the local result without changing the existing frozen manifest."""
    out = RECEIPTS/"snapshot"
    local = folder/"local"
    status = json.loads((out/"status.json").read_text())
    summary = json.loads((out/"summary.json").read_text())
    proof_hash = status["export_sha256"]
    if (digest(folder.parent/"snapshot.json") != digest(out/"sources.json") or
            digest(folder/"proof.ndjson") != proof_hash or summary["sha256"] != proof_hash or
            status != json.loads((RECEIPTS/"status.json").read_text())):
        raise ValueError("Frozen snapshot changed")
    if (json.loads((local/"summary.json").read_text()) != summary or
            (local/"PASS").read_text().strip() != f"Both local checkers accepted the transported export {proof_hash}" or
            (local/"paranoid.txt").read_text().strip() != "Lean default kernel accepts the solution" or
            (local/"lean4lean.txt").read_text().strip().splitlines()[-1] !=
            f"checked {summary['lean4lean_declarations']} declarations"):
        raise ValueError("Mismatched local replay")
    for name in ("tools.json", "summary.json", "lean4lean.txt", "paranoid.txt",
                 "lean4lean.time", "paranoid.time"):
        shutil.copyfile(local/name, out/("local-"+name))
    for module in status["modules"].values():
        if module.get("export_sha256") == proof_hash:
            module["replay"] = "passed"
    status.setdefault("published_utc", status["updated_utc"])
    status.update(local_inventory=True, local_replay=True, updated_utc=timestamp())
    save(out/"status.json", status)
    save(RECEIPTS/"status.json", status)
    print(f"Local replay accepted for the frozen {status['included_modules']}-module snapshot")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument("--local-build", type=Path)
    p.add_argument("--finish-local", action="store_true", help="Update only a matching frozen snapshot")
    args = p.parse_args()
    if args.finish_local:
        finish_local(args.folder.resolve())
    else:
        publish(args.folder.resolve(), args.local_build)
