# Verify the Networks proofs

From the release checkout, enter `networks/lean` and run `./verify.sh`.
It builds every Networks module and its local imports from source, audits
the resulting declarations and replays the export in Lean4Lean and Lean's
reference kernel. The script uses one low-priority worker. It prints the
fresh build directory at the start. That directory holds the proof export
and compilation logs.

The local build requires Python 3, Git, elan and the pinned Lean toolchain.
It reuses the pinned external package cache when available. Otherwise it
runs Lake's cache command in the private directory. No project objects
are imported from a previous build or a rented host. Local project
dependencies are found with `lean --deps`. Wave 2 imports the LIN-MIP-RE port. The verifier
uses the pinned `computability/lean/port/prepare.py` and `changes.json`.
It downloads and prepares the dependency when missing, then checks the
hashes of all 1,174 transformed source files. For an offline build with
a local copy of the archive, use `./verify.sh --lin-archive /path/to/archive.tar.gz`.
The release omits the generated `port/source` directory.

After adding or removing modules run `./verify.sh --refresh` to regenerate
the umbrella. A plain run rejects an out-of-date umbrella.
A clean run produces a new temporary directory every time. To check a
second clean export against a previous SHA256 digest, run
`./verify.sh --expect DIGEST`. To resume a trusted private build and replay,
use `./replay.sh PRIVATE_BUILD_DIRECTORY`. This checks source, dependency
and object hashes before reusing work. Only use directories you created
locally. Add `--private` to leave the shared receipts unchanged.

## Scope of a pass

`Check.lean` inventories every kernel declaration belonging to each imported
Networks module. This includes private and generated declarations. Each
entry gives its kind and transitive axiom dependencies. The inventory
also prints the types of public theorems for inspection. The theorem count
includes automatically generated proofs and auxiliary lemmas.

The export roots comprise every logical declaration in the inventory.
Lean also produces executable helpers for recursors and constructor
indices. Their names and flags remain in the inventory. They are excluded
from the logical declaration count and the two-kernel replay. Identical equation theorems generated in two sibling
modules appear in both module tables but count once in the shared environment. A new
unexpected unsafe or partial declaration fails the audit. The export auditor
checks each logical root's exact hierarchical name and kind and allows
only `propext`, `Classical.choice` and `Quot.sound` as axioms anywhere in
the transitive closure. Both checkers must accept the same SHA256-identified
NDJSON. Lean4Lean counts a group of constructors and recursors as part
of its inductive declaration. Its count therefore differs from the number
of constants in the export.

A new local success writes `../receipts/local/PASS`, a status ledger, and the
source, tool, inventory and checker receipts. A build-only or export-only
run cannot issue a pass. Review the mathematical assumptions and conclusion
in the source and the printed statements separately.

## Wave 2

The frozen manifests and checker receipts are in `../receipts/wave2/snapshot`.
A receipt applies to the exact sources listed in its own `sources.json`.
Source paths are relative to the release root, which corresponds to
`consolidation/` in the development workspace. The umbrella entry
`Networks.lean` refers to `networks/lean/Networks.lean`. Each snapshot
preserves its own umbrella text. Running the local verifier leaves the
published snapshot unchanged.

Start from the release checkout with the matching Lean sources. To compare a
fresh local source build with the published Wave 2 export, run

```sh
./verify.sh --expect "$(cut -d' ' -f1 ../receipts/wave2/snapshot/export.sha256)"
```
