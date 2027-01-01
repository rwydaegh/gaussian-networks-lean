# Verify the Networks proofs

From the release checkout, enter `networks-v2/lean` and run

```sh
python3 -B ../ops/verify/prepare_bcs.py
./verify.sh
```

The first command prepares the BCS sources. The second builds every Networks module and its local imports from source, audits
the resulting declarations and replays the export in Lean4Lean and Lean's
reference kernel. The script uses one low-priority worker. It prints the
fresh build directory at the start. That directory holds the proof export
and compilation logs.

## Source dependencies

The release omits BCS and its four additional dependency trees. The preparation
command downloads only data from five pinned GitHub revisions. It checks every
Lean file against `bcs.tsv` and `external.tsv` before writing it under
`../vendor/bcs`. It never runs the downloaded build scripts. The verifier
uses its own Lean compiler commands and checks the source hashes again as it
copies each file. The pin for `trzstony/BCS_Halting_Lean_4.36.0` is
`011e0349cfd19af9b748a3cfe104b02f6e0440eb`. The four supporting repositories
and their revisions are listed in `prepare_bcs.py`.

To prepare offline from an existing input tree containing `halting-lcs` and
`dependencies`, run the following commands instead of the first command above.

```sh
python3 -B ../ops/verify/prepare_bcs.py --source-dir /path/to/other/vendor/bcs
python3 -B ../ops/verify/prepare_bcs.py --verify
```

The local build requires Python 3.10 or later, Git, elan and the pinned Lean
toolchain. The executables `leanexport`, `lean4lean` and `leanchecker-paranoid`
must be present in the toolchain's `bin` directory. The export auditor expects
Lean 4.36.0 and lean4export format 3.1.0.
The build reuses the pinned mathlib package cache when available. Otherwise it
runs Lake's cache command in the private directory. No project objects
are imported from a previous build or a rented host. Local project
dependencies are found with `lean --deps`. V2 imports the LIN-MIP-RE port. The verifier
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

## Frozen receipts

The frozen manifests and checker receipts are in `../receipts/v2/snapshot`.
A receipt applies to the exact sources listed in its own `sources.json`.
Source paths are relative to the release root, which corresponds to
`consolidation/` in the development workspace. The umbrella entry
`Networks.lean` refers to `networks-v2/lean/Networks.lean`. Each snapshot
preserves its own umbrella text. Running the local verifier leaves the
published snapshot unchanged.

Start from the release checkout with the matching Lean sources. To compare a
fresh local source build with the published V2 export, run

```sh
./verify.sh --expect "$(cut -d' ' -f1 ../receipts/v2/snapshot/export.sha256)"
```

## Lean4Lean reduction limits

Both initial runs of the stock Lean4Lean executable stopped at
`HaltingLCS.NativeQuadraticFiveEmission.prepared_polytime` with a deterministic
timeout. The reference kernel accepted each export. A deterministic timeout
describes a resource limit and leaves the Lean4Lean check incomplete.

The verifier uses the same stock executable with larger finite limits.
Its SHA256 for the Linux x86-64 runs was
`baaec030a70c78562ced2c75866ab0d2410e81ce680b835179ed16570ad5ef97`.
To repeat just that checker from a directory containing `proof.ndjson`, run

```sh
lean4lean --config:etaExpand=100000000 --config:inductiveFuel=100000000 \
  --config:lazyDelta=100000000 --config:recDepth=100000000 \
  --config:whnf=100000000 --config:whnfEager=100000000 --import proof.ndjson
```

The higher limits change neither the proof bytes nor the declarations to
check. The release verifier passes these options directly. It needs no
patched executable. In the snapshot, `checker-attempts.json` records the
original failures, reference results, script hashes and both command lines.
`default-replay.py` is the original driver and `retry.py` is the recovery
driver. These are historical records. For a fresh build use `./verify.sh`.
Use `summary.json` and `status.json` to determine the final result.
