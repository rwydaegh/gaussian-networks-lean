"""Assemble the dependency closure of the verified snapshot. Uses only Python's standard library."""
from pathlib import Path
from hashlib import sha256
import json
import zipfile
import os

base = Path(__file__).resolve().parents[2]
root = base/'networks'
snap = root/'receipts/replay/snapshot'
dest = root/'networks-lean.zip'
sources = json.loads((snap/'sources.json').read_text())
status = json.loads((snap/'status.json').read_text())
paths = set()
for row in sources.values():
    path = (root/'lean/Networks.lean' if row['source']=='Networks.lean' else base/row['source']).resolve()
    assert path.is_relative_to(base) and path.suffix == '.lean'
    assert sha256(path.read_bytes()).hexdigest() == row['sha256'], path
    paths.add(path)
assert all(path in paths for path in (root/'lean/Networks').glob('*.lean'))
assert status['included_modules'] == len(list((root/'lean/Networks').glob('*.lean')))
for name in ['lean','computability/lean','computability/lean/port','six/lean','networks/lean']:
    for f in ('lean-toolchain','lakefile.toml','lake-manifest.json'):
        paths.add(base/name/f)
for f in ('Networks.lean','Check.lean','verify.sh','replay.sh','audit.py'):
    paths.add(root/'lean'/f)
paths.update([root/'README.md',root/'THEOREMS.md',Path(__file__).resolve()])
paths.update((root/'ops/verify').glob('*.py'))
paths.add(root/'ops/verify/README.md')
paths.update(p for p in (root/'receipts').rglob('*') if p.is_file() and p.suffix in {'.txt','.tsv','.time','.json','.sha256','.log'})

out = dest.with_suffix('.tmp')
with zipfile.ZipFile(out,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
    digests=[]
    for p in sorted(paths):
        assert p.is_file() and not p.is_symlink() and p.is_relative_to(base)
        name=p.relative_to(base).as_posix()
        data=p.read_bytes()
        info=zipfile.ZipInfo(name,(2026,12,31,0,0,0))
        info.external_attr=(0o100755 if os.access(p,os.X_OK) else 0o100644)<<16
        z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED)
        digests.append(f'{sha256(data).hexdigest()}  {name}\n')
    z.writestr(zipfile.ZipInfo('SHA256SUMS',(2026,12,31,0,0,0)), ''.join(digests))
with zipfile.ZipFile(out) as z:
    assert z.testzip() is None
out.replace(dest)
print(f'{dest.name}  {len(paths)} files  {sha256(dest.read_bytes()).hexdigest()}')

