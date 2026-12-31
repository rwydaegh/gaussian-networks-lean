# Verify the Networks proofs

Start in `consolidation/networks/lean`. Run `./verify.sh` to build every Networks
module and its local imports from source, audit the resulting declarations
and replay the export in Lean4Lean and Lean's reference kernel. The script
uses one low-priority worker. The fresh build directory is printed at the
start. It holds the proof export and compilation logs.

The local build requires Python 3, Git, elan and the pinned Lean toolchain.
It reuses the pinned external package cache when available. Otherwise it
runs Lake's cache command in the private directory. No project objects
are imported from a previous build or a rented host. Local project
dependencies are found with `lean --deps`. The current proofs require no
LIN port imports. If a future proof imports them, prepare and verify those
sources first using the instructions in the computability project.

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
from the logical declaration count and the two-kernel replay. A new
unexpected unsafe or partial declaration fails the audit. The export auditor
checks each logical root's exact hierarchical name and kind and allows
only `propext`, `Classical.choice` and `Quot.sound` as axioms anywhere in
the transitive closure. Both checkers must accept the same SHA256-identified
NDJSON. Lean4Lean counts a group of constructors and recursors as part
of its inductive declaration. Its count therefore differs from the number
of constants in the export.

A local success writes `../receipts/replay/PASS`, a status ledger, and the
source, tool, inventory and checker receipts. A build-only or export-only
run cannot issue a pass. Review the mathematical assumptions and conclusion
in the source and the printed statements separately.

## Check a frozen remote build

Follow [the remote build steps](../remote/README.md) to create the frozen
source packet, run a clean build and replay, and fetch both data and receipts.
Do not copy remote executables or project objects. The command below uses
the installed local checkers on the data file. This extra check requires
Linux x86-64, Landlock ABI 3 or later and libseccomp. The isolated children
can read their own binaries, system libraries and the proof. They have no
writable filesystem paths or network sockets.

```sh
folder="/tmp/networks-lean-$(id -u)/proofs/RUN/replay"
nice -n 15 python3 -B ../ops/verify/imported.py "$folder"
python3 -B ../ops/verify/publish.py "$folder"
```

Use the configured `NETWORKS_COMPUTE` directory if it differs from the
default above. The published `snapshot/` receipts identify the requested
sources, the imported subset, the remote results and any local kernel replay.
The ledger distinguishes local compilation from checking a downloaded proof.
A remote proof can pass both local kernels even if the remote host supplied
a different proposition. A clean local source build with `--expect DIGEST`
checks the connection between the export and the source on this machine.

For a reproducibility check on the rented host, run
`python3 -B ../ops/verify/repeat.py RUN SECOND`. This rebuilds exactly the
frozen source packet in a separate empty directory. Once it finishes, repeat
the replay, data download and receipt collection for SECOND. Then run
`python3 -B ../ops/verify/repeat.py RUN SECOND --compare RECEIPT.json`.
Both runs must cover the entire packet and have matching inventories,
roots and exports. The two builds share the host and the third-party cache.
