"""Re-audit a remote data file locally without executing any remote code."""
import argparse
import json
import os
import subprocess
from pathlib import Path
import sys
from replay import audit_export, checkers, digest, inventory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--parallel", action="store_true", help="Run both checkers concurrently")
    args = parser.parse_args()
    base = Path(__file__).resolve().parents[2] / "lean"
    os.environ["PATH"] = str(Path.home()/".elan/bin") + os.pathsep + os.environ["PATH"]
    tools = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=base, text=True).strip())/"bin"
    os.environ["PATH"] = str(tools) + os.pathsep + os.environ["PATH"]
    hashes = {name: digest(tools/name) for name in ("lean4lean", "leanchecker-paranoid")}
    folder = args.folder.resolve()
    data = json.loads((folder/"remote-receipts.json").read_text())
    umbrella = folder.parent / "subset.lean"
    if not umbrella.is_file():
        umbrella = folder.parent / "src/Networks.lean"
    modules = {"Networks", *(s.split()[1] for s in umbrella.read_text().splitlines())}
    rows = inventory(data[f"{folder.name}/inventory.txt"].splitlines(), modules)
    logical = {name: row for name, row in rows.items() if not row["unsafe"] and not row["partial"]}
    proof = folder / "proof.ndjson"
    h = digest(proof)
    if h != (folder/"transport.sha256").read_text().split()[0]:
        raise ValueError("Transport digest mismatch")
    out = folder / "local"
    out.mkdir(exist_ok=True)
    (out/"PASS").unlink(missing_ok=True)
    (out/"tools.json").write_text(json.dumps(hashes, indent=2)+"\n")
    summary = audit_export(proof, logical)
    expected = json.loads(data[f"{folder.name}/audit.json"])
    summary.update(sha256=h, compiler_helpers=len(rows)-len(logical))
    if expected != summary:
        raise ValueError("Local inventory disagrees with remote receipt")
    (out/"audit.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(f"Verified the exported inventory: {summary}", flush=True)
    prefix = [sys.executable, "-B", str(Path(__file__).with_name("isolated.py"))]
    checked = checkers(out, proof, parallel=args.parallel, prefix=prefix)
    if any(digest(tools/name) != h for name,h in hashes.items()):
        raise ValueError("Checker changed during replay")
    if digest(proof) != h:
        raise ValueError("Proof changed during replay")
    summary.update(lean4lean_declarations=checked)
    (out/"summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    (out/"PASS").write_text(f"Both local checkers accepted the transported export {h}\n")
    print(summary, flush=True)


if __name__ == "__main__":
    main()
