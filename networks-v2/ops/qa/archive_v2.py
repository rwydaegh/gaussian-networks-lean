"""Check a Networks V2 ZIP in a fresh directory without running a Lean build."""

import argparse
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tempfile
from urllib.parse import unquote, urlsplit
from zipfile import BadZipFile, ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from package_v2 import (BASE, DEFAULT_ZIP, DOCS, EXECUTABLE, LEAN, PORT, PROJECTS, ROOT, VERIFY,
                        checksums, digest, read_file, release_entries, require)


def unpack(archive, base):
    entries = {}
    with ZipFile(archive) as bundle:
        for info in bundle.infolist():
            name = info.orig_filename
            path = PurePosixPath(name)
            require(path.parts and path.as_posix() == name and not path.is_absolute()
                    and not any(p.startswith(".") or p in {"notes", "vendor"} for p in path.parts)
                    and not any(c in name for c in "\\:\r\n\x00"), f"Invalid ZIP entry {name!r}")
            path = Path(path)
            require(path not in entries, f"Duplicate ZIP entry {name!r}")
            require(path == Path("SHA256SUMS") or path.parts[0] in {"networks-v2", "lean", "six", "computability"},
                    f"Unexpected archive path {path}")
            mode = info.external_attr >> 16
            permissions = 0o755 if path in EXECUTABLE else 0o644
            require(mode == (stat.S_IFREG | permissions) and not info.is_dir(), f"Invalid file mode for {path}")
            entries[path] = bundle.read(info)
    require(entries.pop(Path("SHA256SUMS"), None) == checksums(entries), "ZIP contents differ from SHA256SUMS")
    for path, data in entries.items():
        dest = base / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as stream:
            stream.write(data)
        dest.chmod(0o755 if path in EXECUTABLE else 0o644)
    return entries


def check_lake_paths(base):
    projects = {base / path for path in (*PROJECTS.values(), PORT)}
    revisions = {}
    for project in projects:
        manifest = json.loads((project / "lake-manifest.json").read_bytes())
        for package in manifest["packages"]:
            if package["type"] == "path":
                location = Path(package["dir"])
                require(not location.is_absolute() and (project / location).resolve() in projects,
                        f"Local Lake package path escapes the checkout in {project.relative_to(base)}")
            else:
                rev = package["rev"]
                require(package["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", rev)
                        and package["url"].startswith("https://"), f"Unpinned Lake package {package['name']}")
                require(revisions.setdefault(package["name"], rev) == rev,
                        f"Lake revisions disagree for {package['name']}")


def check_links(base):
    for path in [*DOCS, VERIFY / "README.md"]:
        for target in re.findall(r"\]\(([^\s)]+)\)", (base / path).read_text()):
            url = urlsplit(target)
            if url.scheme in {"https", "http", "mailto"} or not url.path:
                continue
            link = (base / path.parent / unquote(url.path)).resolve()
            require(not url.scheme and link.is_relative_to(base) and link.exists(), f"Invalid link in {path}: {target}")


def check_checkout(base, entries, omitted, args):
    # Execute project tooling only when it matches the checkout running this QA.
    for path, data in entries.items():
        if path.suffix in {".py", ".sh"}:
            require(data == read_file(BASE, path), f"Executable source differs from this QA's checkout: {path}")
    env = dict(os.environ, HOME=str(base / "home"), XDG_CACHE_HOME=str(base / "cache"))
    for name in ("PYTHONHOME", "PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH", "ELAN_HOME"):
        env.pop(name, None)

    def run(*command, quiet=False):
        subprocess.run(command, cwd=base / LEAN, env=env, check=True,
                       stdout=subprocess.DEVNULL if quiet else None)

    def python(script, *options):
        run(sys.executable, "-B", base / script, *options)

    run("./verify.sh", "--help", quiet=True)
    python(ROOT / "ops/statements.py")
    require(read_file(base, ROOT / "STATEMENTS.md") == entries[ROOT / "STATEMENTS.md"],
            "STATEMENTS.md does not match regeneration from the frozen inventory")

    restored = []
    if args.lin_archive or args.fetch_lin:
        options = ["--archive", args.lin_archive.resolve(strict=True)] if args.lin_archive else []
        python(PORT / "prepare.py", *options)
        python(PORT / "prepare.py", "--verify")
        restored.append(PORT)
    if args.bcs_source_dir or args.fetch_bcs:
        options = ["--source-dir", args.bcs_source_dir.resolve(strict=True)] if args.bcs_source_dir else []
        python(VERIFY / "prepare_bcs.py", *options)
        python(VERIFY / "prepare_bcs.py", "--verify")
        restored.append(ROOT / "vendor/bcs")
    verified = [path for path in omitted if any(path.is_relative_to(folder) for folder in restored)]
    for path in verified:
        require(digest(read_file(base, path)) == omitted[path], f"Reconstructed source mismatch for {path}")
    print(f"Reconstructed {len(verified)} of {len(omitted)} locked snapshot inputs in isolation.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, nargs="?", default=DEFAULT_ZIP)
    lin = parser.add_mutually_exclusive_group()
    lin.add_argument("--lin-archive", type=Path, help="Prepare LIN from this copy of the pinned upstream tarball")
    lin.add_argument("--fetch-lin", action="store_true", help="Download the pinned LIN archive")
    bcs = parser.add_mutually_exclusive_group()
    bcs.add_argument("--bcs-source-dir", type=Path, help="Prepare BCS from this authorized local vendor/bcs input tree")
    bcs.add_argument("--fetch-bcs", action="store_true", help="Download BCS sources using the bundled revision pins")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="networks-v2-archive.") as temporary:
            base = Path(temporary).resolve()
            entries = unpack(args.archive, base)
            expected, omitted = release_entries(base)
            require(entries == expected, "Archive has files outside the V2 release closure")
            check_lake_paths(base)
            check_links(base)
            check_checkout(base, entries, omitted, args)
    except (OSError, ValueError, KeyError, BadZipFile, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
    print(f"Archive isolation checks passed for {len(entries)} files.")


if __name__ == "__main__":
    main()
