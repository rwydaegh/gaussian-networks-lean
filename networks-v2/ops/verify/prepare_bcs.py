"""Prepare only the source files named by the two SHA256 manifests. No upstream scripts run."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import tarfile
import tempfile
import time
from urllib.parse import quote
from urllib.request import urlopen

from pinned import ROOT, REVISION, all_modules, modules

# Keys are directories in the prepared tree. The first repository already has
# a halting-lcs subdirectory, so preserve that part of its paths.
PINS = {
    "halting-lcs": ("trzstony/BCS_Halting_Lean_4.36.0", REVISION),
    "PaperLib": ("google-deepmind/formal-papers", "73c76b4ba5589d4214cc55baeacc7d3984d29c86"),
    "CslibFrontier": ("cslib-community/cslib-frontier", "3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c"),
    "TauCeti": ("TauCetiProject/TauCeti", "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"),
    "Cslib": ("leanprover/cslib", "22b39634cb3dc80d829683ad1f65c5680b722309"),
}
MAX_SOURCE = 16 * 1024**2


def checked(data, expected, path):
    if len(data) > MAX_SOURCE or sha256(data).hexdigest() != expected:
        raise ValueError(f"Unexpected source bytes for {path}")
    return data


def plan():
    for name, (path, expected) in all_modules().items():
        if name in modules():
            yield "halting-lcs", path.relative_to(ROOT), path, expected
        else:
            rel = path.relative_to(ROOT).parts
            index = rel.index("dependencies")
            package = rel[index+1]
            upstream = Path(*rel[index+2:])
            yield package, upstream, ROOT/"dependencies"/package/upstream, expected


def fetch(url):
    for attempt in range(3):
        try:
            return urlopen(url, timeout=90)
        except OSError:
            if attempt == 2:
                raise
            time.sleep(2**attempt)


def downloads(package, needed):
    repo, revision = PINS[package]
    if package == "PaperLib":
        # The complete formal-papers repository is large. We use only a few files.
        for rel in needed:
            with fetch(f"https://raw.githubusercontent.com/{repo}/{revision}/{quote(str(rel))}") as response:
                yield rel, response.read(MAX_SOURCE + 1)
        return
    names = {str(rel): rel for rel in needed}
    with fetch(f"https://codeload.github.com/{repo}/tar.gz/{revision}") as response:
        with tarfile.open(fileobj=response, mode="r|gz") as archive:
            for entry in archive:
                rel = names.pop(entry.name.partition("/")[2], None)
                if rel is None:
                    continue
                if not entry.isfile() or not 0 <= entry.size <= MAX_SOURCE:
                    raise ValueError(f"Unexpected archive entry {entry.name}")
                yield rel, archive.extractfile(entry).read(MAX_SOURCE + 1)
                if not names:
                    break
    if names:
        raise ValueError(f"Incomplete archive for {package}, missing {next(iter(names))}")


def local_sources(source, package, needed):
    if package == "halting-lcs":
        base = source
    else:
        base = source/"dependencies"/package
        if not base.is_dir():
            base = source/".git/bcs-intake/dependencies"/package
    for rel in needed:
        path = base/rel
        if path.resolve() != path or not path.is_file():
            raise ValueError(f"Missing or symlinked source {path}")
        yield rel, path.read_bytes()


def prepare(source=None, verify=False):
    if verify or (ROOT/".git/bcs-intake/dependencies").is_dir():
        # A development checkout can keep the extra sources in its private intake.
        from pinned import source as pinned_source
        for name in all_modules():
            pinned_source(name, external=True)
        return
    missing = {p: {} for p in PINS}
    for package, rel, dest, expected in plan():
        if dest.resolve() != dest or dest.suffix != ".lean" or not dest.is_relative_to(ROOT):
            raise ValueError(f"Invalid source destination {dest}")
        if dest.exists():
            checked(dest.read_bytes(), expected, dest)
        else:
            missing[package][rel] = (dest, expected)
    for package, needed in missing.items():
        if not needed:
            continue
        print(f"Preparing {len(needed)} pinned {package} sources", flush=True)
        stream = local_sources(source.resolve(), package, needed) if source else downloads(package, needed)
        for rel, data in stream:
            dest, expected = needed[rel]
            checked(data, expected, rel)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=dest.parent) as tmp:
                tmp.write(data)
                tmp.flush()
                os.link(tmp.name, dest)
    for _, _, path, h in plan():
        checked(path.read_bytes(), h, path)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--source-dir", type=Path, help="Local vendor/bcs input tree for an offline copy")
    group.add_argument("--verify", action="store_true", help="Check all hashes without copying or downloading")
    args = p.parse_args()
    prepare(args.source_dir, args.verify)
    print(f"Verified {len(all_modules())} pinned sources for BCS {REVISION}")

