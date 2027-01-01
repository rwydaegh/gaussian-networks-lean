"""Private, serial source build for the local packages used by Networks."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import time

import pinned

ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT.parent
LEAN = ROOT / "lean"
PORT = BASE / "computability/lean/port/source"
PROJECTS = {"Letters": BASE / "lean", "Six": BASE / "six/lean",
            "Capacity": BASE / "computability/lean", "Networks": LEAN,
            **dict.fromkeys(("Advance", "LinearTest", "Recovery", "UniformProof"), PORT)}
OPTIONS = ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
PORT_OPTIONS = ["-s65536", "-DmaxHeartbeats=1000000"]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


SIDECARS = (".olean.private", ".olean.server", ".ir", ".ir.sig")


def sidecars(obj):
    return {ext: digest(obj.with_suffix(ext)) for ext in SIDECARS if obj.with_suffix(ext).is_file()}


def label(path):
    return str(path.relative_to(BASE)).replace("/vendor/bcs/.git/bcs-intake/", "/vendor/bcs/")


def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)


def module_path(name):
    if not all(s.isidentifier() for s in name.split(".")):
        raise ValueError(f"Invalid module {name!r}")
    return Path(*name.split("."))


def source_path(name):
    path = pinned.source(name, external=True)
    return path if path else PROJECTS[name.split(".")[0]] / module_path(name).with_suffix(".lean")


class Build:
    def __init__(self, work, tools, packages):
        self.work = work
        self.lib = work / "lib"
        self.src = work / "sources"
        self.logs = work / "logs"
        self.logs.mkdir(exist_ok=True)
        self.src.mkdir(exist_ok=True)
        # Lean --deps requires an existing root directory for not-yet-built imports.
        for namespace in set(PROJECTS) | {n.partition(".")[0] for n in pinned.all_modules()}:
            (self.lib / namespace).mkdir(parents=True, exist_ok=True)
        self.tools = tools
        self.env = dict(os.environ, LEAN_NUM_THREADS="1",
                        LEAN_PATH=os.pathsep.join(map(str, [self.lib, *packages])),
                        PATH=str(tools) + os.pathsep + os.environ["PATH"])
        self.index = {}
        self.visiting = set()
        self.stamps = work / "stamps"
        self.stamps.mkdir(exist_ok=True)
        self.version = digest(tools / "lean")
        self.manifest = digest(LEAN / "lake-manifest.json")

    def snapshot(self, name):
        rel = module_path(name).with_suffix(".lean")
        src = source_path(name)
        if src.is_symlink() or not src.is_file():
            raise ValueError(f"Missing or invalid source {src}")
        dest = self.src / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        data = src.read_bytes()
        pinned.validate(name, data)
        dest.write_bytes(data)
        return rel, sha256(data).hexdigest()

    def dependencies(self, rel):
        lines = subprocess.check_output(["lean", "--deps", rel], cwd=self.src,
                                        env=self.env, text=True)
        deps = []
        for line in lines.splitlines():
            obj = Path(line).resolve()
            if obj.is_relative_to(self.lib):
                dep = ".".join(obj.relative_to(self.lib).with_suffix("").parts)
                if dep not in deps:
                    deps.append(dep)
            elif not obj.is_file():
                raise ValueError(f"Missing external dependency {obj}")
        return deps

    def build(self, name):
        if name in self.index:
            return self.index[name]
        if name in self.visiting:
            raise ValueError(f"Cyclic import at {name}")
        self.visiting.add(name)
        try:
            rel, src_hash = self.snapshot(name)
            deps = self.dependencies(rel)
            inputs = {n: self.build(n)["key"] for n in deps}
            if name in pinned.all_modules():
                opts = pinned.options(name)
            else:
                opts = PORT_OPTIONS if PROJECTS[name.split(".")[0]] == PORT else OPTIONS
            row = dict(source=label(source_path(name)), sha256=src_hash,
                       dependencies=deps, options=opts)
            key = sha256(json.dumps([row, inputs, self.version, self.manifest],
                                    sort_keys=True).encode()).hexdigest()
            source_key = sha256(json.dumps([
                name, (self.src / rel).read_text(),
                [self.index[d]["source_key"] for d in deps]]).encode()).hexdigest()
            obj = self.lib / rel.with_suffix(".olean")
            stamp = self.stamps / (name + ".json")
            old = json.loads(stamp.read_text()) if stamp.is_file() else {}
            if (old.get("key") == key and obj.is_file() and
                    old["object_sha256"] == digest(obj) and old.get("sidecars") == sidecars(obj)):
                old["source_key"] = source_key
                self.index[name] = old
                return old
            print(f"Building {name}", flush=True)
            stamp.unlink(missing_ok=True)
            obj.parent.mkdir(parents=True, exist_ok=True)
            for ext in SIDECARS:
                obj.with_suffix(ext).unlink(missing_ok=True)
            log = self.logs / (name + ".log")
            start = time.monotonic()
            with log.open("wb") as stream:
                proc = subprocess.run(["lean", "-j1", *opts, "-o", obj, rel],
                                      cwd=self.src, env=self.env,
                                      stdout=stream, stderr=subprocess.STDOUT)
            if proc.returncode:
                raise RuntimeError(f"Failed {name} ({proc.returncode})\n{log.read_text()[-5000:]}")
            row.update(key=key, source_key=source_key, object_sha256=digest(obj), sidecars=sidecars(obj), seconds=round(time.monotonic()-start, 2))
            self.index[name] = row
            save(stamp, row)
            return row
        finally:
            self.visiting.remove(name)
