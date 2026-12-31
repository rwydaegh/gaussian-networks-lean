"""Rebuild one frozen source packet in a second empty directory on the same host."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

from replay import digest
from build import save


def launch(state, first, second):
    if (state/"destroyed").exists() or not (state/"ready").is_file():
        raise ValueError("Host offline")
    packet = json.loads((first/"snapshot.json").read_text())
    second.mkdir(mode=0o700)
    for name in ("clean-build.py", "snapshot.json"):
        shutil.copyfile(first/name, second/name)
    source = second/"src"
    for module, row in packet.items():
        if not all(s.isidentifier() for s in module.split(".")):
            raise ValueError(f"Bad module name {module}")
        rel = Path(*module.split(".")).with_suffix(".lean")
        (source/rel.parent).mkdir(parents=True, exist_ok=True)
        shutil.copyfile(first/"src"/rel, source/rel)
        if digest(source/rel) != row["sha256"]:
            raise ValueError(f"Changed frozen input {module}")
    shutil.copyfile(first/"src/Check.lean", source/"Check.lean")
    remote = "/workspace/network-verify/"
    target = remote + second.name
    env = (first/"env").read_text().replace(remote+first.name+"/", target+"/")
    if target+"/lib" not in env:
        raise ValueError("Missing new library directory")
    (second/"env").write_text(env)
    archive = second/"sources.tar.gz"
    with tarfile.open(archive, "w:gz", compresslevel=2) as tar:
        for name in ("env", "src", "clean-build.py", "snapshot.json"):
            tar.add(second/name, arcname=name)
    cmd = (f"set -eu; mkdir {target}; cd {target}; tar xzf -; source ./env; "
           "nohup python3 -B clean-build.py </dev/null >build.log 2>&1 & echo $!")
    with archive.open("rb") as stream:
        subprocess.run([state/"ss", cmd], stdin=stream, check=True)


def compare(first, second, out):
    if digest(first/"snapshot.json") != digest(second/"snapshot.json"):
        raise ValueError("Different source manifests")
    for f in ("src/Check.lean", "clean-build.py", "replay/replay.py", "replay/audit.py"):
        if digest(first/f) != digest(second/f):
            raise ValueError(f"Different verification input {f}")
    receipts = [json.loads((d/"replay/remote-receipts.json").read_text()) for d in (first,second)]
    for name in ("replay/tools.json", "replay/inventory.txt", "replay/summary.json", "replay/PASS",
                 "replay/roots.txt", "replay/export.sha256"):
        if receipts[0][name] != receipts[1][name]:
            raise ValueError(f"Independent builds disagree on {name}")
    if any("subset.json" in data for data in receipts):
        raise ValueError("Cannot certify a release from subset builds")
    hashes = [digest(d/"replay/proof.ndjson") for d in (first, second)]
    if hashes[0] != hashes[1] or hashes[0] != json.loads(receipts[0]["replay/summary.json"])["sha256"]:
        raise ValueError("Different proof exports")
    report = dict(source_manifest_sha256=digest(first/"snapshot.json"),
                  export_sha256=hashes[0], export_bytes=(first/"replay/proof.ndjson").stat().st_size,
                  inventory_sha256=digest_text(receipts[0]["replay/inventory.txt"]),
                  same_host=True, independent_source_builds=2,
                  verifier_files={f:digest(first/f) for f in
                                  ("src/Check.lean","clean-build.py","replay/replay.py","replay/audit.py")},
                  runs=[{k:d[k].strip() for k in ("replay/export.time","replay/lean4lean.time",
                                                  "replay/paranoid.time")} for d in receipts])
    save(out, report)
    print(f"Identical clean exports: {hashes[0]}")


def digest_text(s):
    from hashlib import sha256
    return sha256(s.encode()).hexdigest()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("first")
    p.add_argument("second")
    p.add_argument("--compare", type=Path, help="Compare two downloaded runs and write this receipt")
    args = p.parse_args()
    state = Path(os.environ.get("NETWORKS_COMPUTE", f"/tmp/networks-lean-{os.getuid()}"))
    if not all(re.fullmatch(r"[a-zA-Z0-9_-]+", n) for n in (args.first,args.second)) or args.first == args.second:
        p.error("Two different run names required")
    pair = [state/"proofs"/n for n in (args.first,args.second)]
    if args.compare:
        compare(*pair, args.compare)
    else:
        launch(state, *pair)
