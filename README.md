# The uncomputability of Gaussian network capacity

Lean 4 proofs for [the paper by Robin Wydaeghe](https://doi.org/10.5281/zenodo.25844181). [Networks.Manuscript.main](networks-v2/lean/Networks/Final.lean) proves both main theorem statements and the scalar interference corollary without additional mathematical assumptions.

* [Theorem 1](networks-v2/lean/Networks/TheoremOne.lean) characterizes the attainable capacities. One fixed graph with positive dyadic gains realizes every positive lower semicomputable real. One network has capacity of halting degree. A fixed number of scalar interference users suffices for the same range of sum capacities.
* [Theorem 2](networks-v2/lean/Networks/TheoremTwo.lean) proves the optimal order of the uniform additive error. It includes a computable upper bound and the obstruction for algorithms given the cut-set value.

The [theorem map](networks-v2/PAPER.md) describes the model and explains where the formal proofs differ from the text. The [printed statements](networks-v2/STATEMENTS.md) include their axiom dependencies. The [original release](https://github.com/rwydaegh/gaussian-networks-lean/tree/ae58f05ca0d2fa861b2e5a3a55de53859f364725) accompanies the first version of the paper and verifies selected reductions.

## Verification

Two clean builds on the same host gave [identical proof exports](networks-v2/receipts/v2/snapshot/rebuild.json). Lean4Lean and Lean’s reference kernel accepted the export on two machines. Lean4Lean checked 158,128 declarations including dependencies. It required [higher computation limits](networks-v2/receipts/v2/snapshot/checker-attempts.json) on the stock binary. The [verification record](networks-v2/README.md) includes the counts, scope and links to the receipts.

To repeat the verification, install the prerequisites in the [build guide](networks-v2/ops/verify/README.md) and run these commands from the repository root.

```sh
sha256sum --quiet -c SHA256SUMS
cd networks-v2/lean
python3 -B ../ops/verify/prepare_bcs.py
./verify.sh --private --expect b181bdbc91a293a8f89887e95d66c680c2316f47b92a0834f605b311bcd88ec2
```
