"""Export every logical declaration in the umbrella and check one proof in two kernels."""
import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time

if not (Path(__file__).parent / "audit.py").is_file():
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean"))
from audit import audit_export, inventory

# Stock Lean4Lean uses finite fuel for six forms of reduction and recursion.
# The large imported BCS declaration prepared_polytime exceeds the default.
FUEL = dict.fromkeys(("etaExpand", "inductiveFuel", "lazyDelta", "recDepth", "whnf", "whnfEager"), 100_000_000)
LEAN4LEAN_FLAGS = [f"--config:{name}={value}" for name, value in FUEL.items()]


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for buf in iter(lambda: f.read(2**20), b""):
            h.update(buf)
    return h.hexdigest()


def run(out, stage, cmd, stdout=None):
    target = stdout or out / f"{stage}.txt"
    print(f"{stage} starting", flush=True)
    t = time.monotonic()
    with target.open("wb") as stream, (out/f"{stage}.err").open("wb") as err:
        proc = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=stream, stderr=err)
    (out/f"{stage}.time").write_text(f"elapsed_seconds={time.monotonic()-t:.2f} exit_status={proc.returncode}\n")
    if proc.returncode or (out/f"{stage}.err").stat().st_size:
        raise RuntimeError(f"{stage} failed, see {out}/{stage}.err and {target}")
    print(f"{stage} done in {time.monotonic()-t:.1f} s", flush=True)


def checkers(out, proof, parallel=False, prefix=(), progress=print):
    commands = {"lean4lean": ["lean4lean", *LEAN4LEAN_FLAGS, "--import", str(proof)],
                "paranoid": ["leanchecker-paranoid", "--from-export", str(proof)]}

    def check(stage):
        progress(stage)
        run(out, stage, [*prefix, *commands[stage]])
        txt = (out/f"{stage}.txt").read_text()
        if stage == "lean4lean":
            if not re.fullmatch(r"checked [1-9][0-9]* declarations", txt.strip().splitlines()[-1]):
                raise ValueError("Missing Lean4Lean acceptance")
        elif txt.strip() != "Lean default kernel accepts the solution":
            raise ValueError("Missing reference kernel acceptance")
    if parallel:
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            list(pool.map(check, commands))
    else:
        for stage in commands:
            check(stage)
    return int((out/"lean4lean.txt").read_text().strip().splitlines()[-1].split()[1])


def replay(out, parallel=False, progress=print, on_inventory=None, export_only=False):
    out.mkdir(parents=True, exist_ok=True)
    (out/"PASS").unlink(missing_ok=True)
    tools = {tool: digest(shutil.which(tool))
             for tool in ("lean", "leanexport", "lean4lean", "leanchecker-paranoid")}
    (out/"tools.json").write_text(json.dumps(tools, indent=2)+"\n")
    modules = {"Networks", *(line.split()[1] for line in Path("Networks.lean").read_text().splitlines()
                             if line.startswith("import "))}
    progress("inventory")
    run(out, "inventory", ["lean", "-j1", "Check.lean"])
    rows = inventory((out/"inventory.txt").read_text().splitlines(), modules)
    if on_inventory:
        on_inventory(rows)
    logical = {name: row for name, row in rows.items() if not row["unsafe"] and not row["partial"]}
    if not logical:
        raise ValueError("No logical roots")
    names = [row["root"] for row in logical.values()]
    (out/"roots.txt").write_text("".join(n+"\n" for n in names))
    progress("export")
    proof = out / "proof.ndjson"
    # Linux derives the total argument limit from the soft stack limit.
    # A large inventory may exceed the default 2 MiB limit.
    if sys.platform.startswith("linux"):
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = 32 * 2**20
        if hard != resource.RLIM_INFINITY:
            target = min(target, hard)
        if soft != resource.RLIM_INFINITY and soft < target:
            resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
    run(out, "export", ["leanexport", "Networks", "--", *names], proof)
    sha = digest(proof)
    (out/"export.sha256").write_text(f"{sha}  proof.ndjson\n")
    print(f"Exported {len(logical)} logical roots. SHA256 {sha}", flush=True)
    summary = audit_export(proof, logical)
    summary.update(sha256=sha, compiler_helpers=len(rows)-len(logical))
    (out/"audit.json").write_text(json.dumps(summary, indent=2)+"\n")
    if export_only:
        return summary
    checked = checkers(out, proof, parallel, progress=progress)
    if digest(proof) != sha:
        raise ValueError("Export changed during replay")
    summary.update(lean4lean_declarations=checked, lean4lean_fuel=FUEL)
    (out/"summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    (out/"PASS").write_text(f"Both kernels accepted {sha}\n")
    return summary


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--parallel", action="store_true", help="Run the independent checkers concurrently")
    p.add_argument("--export-only", action="store_true")
    args = p.parse_args()
    print(replay(args.out, args.parallel, export_only=args.export_only))
