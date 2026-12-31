#!/usr/bin/env python3
"""Materialize the pinned LIN-MIP* = RE dependency for Lean 4.36.

Only the selected .lean files are read. Check each original and each
transformed file against its digest before writing to the local package.
"""
import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import tarfile
from urllib.request import urlopen


REV = "f133c72a8c1c1b05e0debc68cca518eb3680ba52"
URL = f"https://codeload.github.com/haochenxu-tcs/LIN-MIP-RE/tar.gz/{REV}"
HERE = Path(__file__).resolve().parent


def check(data, expected, what):
    if sha256(data).hexdigest() != expected:
        raise SystemExit(f"Checksum mismatch for {what}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="Local copy of " + URL)
    parser.add_argument("--verify", action="store_true", help="Check the prepared sources offline")
    args = parser.parse_args()
    changes = json.loads((HERE / "changes.json").read_text(encoding="utf-8"))
    dest = HERE / "source"
    ready = {}
    if args.verify:
        for name, (_, expected, _) in changes.items():
            check((dest / name).read_bytes(), expected, name)
        print(f"Verified {len(changes)} files at {dest}")
        return
    if args.archive:
        data = args.archive.read_bytes()
    else:
        with urlopen(URL, timeout=120) as response:
            data = response.read()
    with tarfile.open(fileobj=BytesIO(data), mode="r:gz") as archive:
        for name, (original, expected, edits) in changes.items():
            path = dest / name
            if not path.resolve().is_relative_to(dest.resolve()) or path.suffix != ".lean":
                raise SystemExit(f"Invalid source path {name}")
            raw = archive.extractfile(f"LIN-MIP-RE-{REV}/LIN-PZK/{name}").read()
            check(raw, original, "upstream " + name)
            lines = raw.decode("utf-8").splitlines(keepends=True)
            for start, end, replacement in reversed(edits):
                lines[start:end] = [replacement]
            result = "".join(lines).encode("utf-8")
            check(result, expected, "ported " + name)
            if path.exists():
                check(path.read_bytes(), expected, "existing " + name)
            else:
                ready[path] = result
    for path, data in ready.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as file:
            file.write(data)
    print(f"Prepared {len(changes)} files at {dest} from {REV}")


if __name__ == "__main__":
    main()
