"""Repeat a timed-out stock Lean4Lean import on an unchanged, reference-accepted export."""
import json
from pathlib import Path
import re
import shutil
import sys
from replay import FUEL, LEAN4LEAN_FLAGS, digest, run

out = Path(sys.argv[1])
proof = out/"proof.ndjson"
summary = json.loads((out/"audit.json").read_text())
h = summary["sha256"]
if digest(proof) != h or (out/"export.sha256").read_text().split()[0] != h:
    raise ValueError("The export changed")
if (out/"paranoid.txt").read_text().strip() != "Lean default kernel accepts the solution" or not (
        out/"paranoid.time").read_text().strip().endswith("exit_status=0") or (out/"paranoid.err").stat().st_size:
    raise ValueError("Missing acceptance of the same proof by the reference kernel")
if "(kernel) deterministic timeout" not in (out/"lean4lean.err").read_text() or (out/"PASS").exists():
    raise ValueError("Expected a failed deterministic resource limit")
tools = json.loads((out/"tools.json").read_text())
if any(digest(shutil.which(n)) != expected for n,expected in tools.items()):
    raise ValueError("Changed checker binary")
for ext in ("txt","time","err"):
    src = out/f"lean4lean.{ext}"
    dst = out/f"default-lean4lean.{ext}"
    if dst.exists():
        raise ValueError("Prior retry exists")
    src.rename(dst)
(out/"fuel.json").write_text(json.dumps(FUEL, indent=2)+"\n")
run(out, "lean4lean", ["lean4lean", *LEAN4LEAN_FLAGS, "--import", str(proof)])
last = (out/"lean4lean.txt").read_text().strip().splitlines()[-1]
if not re.fullmatch(r"checked [1-9][0-9]* declarations", last) or digest(proof) != h:
    raise ValueError("Missing acceptance of the same proof")
summary.update(lean4lean_declarations=int(last.split()[1]), lean4lean_fuel=FUEL)
(out/"summary.json").write_text(json.dumps(summary, indent=2)+"\n")
(out/"PASS").write_text(f"Both kernels accepted {h}\n")
print(summary, flush=True)
