"""Read-only, source-only mapping of pinned BCS and its four additional dependency trees."""
from functools import cache
from hashlib import sha256
from pathlib import Path

REVISION = "011e0349cfd19af9b748a3cfe104b02f6e0440eb"
ROOT = Path(__file__).resolve().parents[2] / "vendor/bcs"
MANIFEST = Path(__file__).with_name("bcs.tsv")
EXTERNAL = MANIFEST.with_name("external.tsv")
MANIFEST_HASH = "04cf172f00106098a002c1c732064b775d0834ff88746e6ab7e753512413ecfe"
EXTERNAL_HASH = "97bd388122a0b8b176907df59222953b8e9bdaba5dc4bdcb5b636e3103a84397"


def read(path, expected, root):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"Unexpected source manifest {path}")
    return {n: (root/p, h) for n, h, p in (line.split("\t") for line in data.decode().splitlines())}


@cache
def modules():
    return read(MANIFEST, MANIFEST_HASH, ROOT)


@cache
def all_modules():
    # The development checkout keeps the auxiliary source trees outside Git's tracked files.
    base = ROOT if (ROOT/"dependencies").is_dir() else ROOT/".git/bcs-intake"
    return modules() | read(EXTERNAL, EXTERNAL_HASH, base)


def source(name, *, external=True):
    """Match exact module names. Routine remote iterations use separately built packages."""
    row = (all_modules() if external else modules()).get(name)
    if row is None:
        return None
    path, expected = row
    if path.resolve() != path or not path.is_file() or sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Missing or modified {name}. Expected {path} for BCS {REVISION}")
    return path


def validate(name, data):
    if name in all_modules() and sha256(data).hexdigest() != all_modules()[name][1]:
        raise ValueError(f"Pinned input changed for {name}")


def options(name):
    if name.startswith("Papers.LowTotalDegree."):
        return ["-s65536", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true"]
    if name.startswith("CslibFrontier."):
        return ["-s65536", "-DautoImplicit=false"]
    return ["-s65536"]


if __name__ == "__main__":
    for module in all_modules():
        source(module, external=True)
    print(f"Matched {len(modules())} BCS sources plus {len(all_modules())-len(modules())} "
          f"auxiliary sources for {REVISION}")
