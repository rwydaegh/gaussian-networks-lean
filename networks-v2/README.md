# The uncomputability of Gaussian network capacity

Lean formalization of [the preprint by Robin Wydaeghe](https://doi.org/10.5281/zenodo.25844181). These proofs use real, scalar Gaussian channels with rational gains and operational definitions of capacity.

[Theorem map](PAPER.md) · [Printed statements and axioms](STATEMENTS.md) · [Build guide](ops/verify/README.md)

## Scope

[Manuscript.main](lean/Networks/Final.lean) combines the following results without any additional mathematical assumptions.

* **Range of capacities.** [TheoremOne](lean/Networks/TheoremOne.lean) proves that the possible capacities are exactly the finite nonnegative lower semicomputable reals. A single directed acyclic graph works for all positive targets with strictly positive dyadic gains. One fixed network has a capacity of halting degree.
* **Scalar interference.** The same set of values occurs as sum capacities with one fixed number of users. Both classifications cover nats and bits and both power constraints.
* **Uniform approximation.** [TheoremTwo](lean/Networks/TheoremTwo.lean) gives a single computable estimate and a matching lower bound up to absolute constants. It includes the promise problem and cut-set information. The unrestricted error grows linearly in the number of nodes. With gains bounded by one it grows logarithmically.

The Lean proofs cover the two main theorem statements and the scalar corollary. Some intermediate arguments differ from those in the preprint. The [theorem map](PAPER.md) describes the operational model, the quantifiers and the main differences. Some auxiliary lemmas take hypotheses discharged elsewhere. The three top-level conclusions have no such inputs.

## Verification record

Both [clean builds](receipts/v2/snapshot/rebuild.json) on the same host gave byte-identical exports. Each build started with a separate [source preparation](receipts/v2/snapshot/preparation.json). The total of 5,394 source modules includes the umbrella and the pinned dependencies.

The [inventory](receipts/v2/snapshot/inventory.txt) covers all 995 Networks modules, with 24,694 logical declarations including 16,589 theorem declarations. These counts include private and generated lemmas. The [export](receipts/v2/snapshot/summary.json) contains 162,980 constants including dependencies. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Lean4Lean](receipts/v2/snapshot/lean4lean.txt) checked 158,128 declarations. [Lean’s reference kernel](receipts/v2/snapshot/paranoid.txt) accepted the same export. Lean4Lean groups inductive declarations differently from the export. Both first attempts with its default computation limits timed out on the same imported declaration. Both replays passed with [larger finite limits](receipts/v2/snapshot/checker-attempts.json) and the original checker binary and proof files.

On a second machine [Lean4Lean](receipts/v2/snapshot/local-lean4lean.txt) and [the reference kernel](receipts/v2/snapshot/local-paranoid.txt) accepted the identical export. The [local inventory](receipts/v2/snapshot/local-summary.json) agrees with the build host. The [interface comparison](receipts/v2/interface.json) records the unchanged declarations from the 197-module first release.

## Verification

Run the following commands at the checkout root. The [guide](ops/verify/README.md) lists prerequisites, dependency hashes and instructions for offline use.

```sh
sha256sum --quiet -c SHA256SUMS
cd networks-v2/lean
python3 -B ../ops/verify/prepare_bcs.py
./verify.sh --private --expect "$(cut -d' ' -f1 ../receipts/v2/snapshot/export.sha256)"
```

The checker inventories all logical declarations in the Networks modules and checks transitive axioms. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The axiom report does not count mathematical hypotheses, which are visible in the theorem types.

