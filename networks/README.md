# Noncomputable Capacities of Gaussian Networks

Private Lean checkpoint, 31 December 2026. **The existence of a single hard network remains open in this formalization.** The strongest operational theorem here is [Networks.Combined.transfer](lean/Networks/Combined.lean). It gives an exact reduction from an interference channel to a single-message relay network.

## What the proof establishes

Start with any finite rational scalar interference channel with unit powers. Core achievability uses independent messages, per-codeword block power and average joint decoding error. Suppose one achievable rate vector has coordinates at most half a bit, and the sum of the information rates for arbitrary dependent labels under the individual expected block power limits is bounded by the sum of these rates plus a finite multiple of the total correlation per use. These are explicit hypotheses. Lean proves that this sum is the independent-message sum capacity and constructs a fixed, finite, single-source, single-destination network of strictly causal scalar relays. Its capacity is computable if and only if the original sum is computable.

Write C for the core sum in nats, k for the number of users and d for log(2)/2. The proof chooses a finite integer m at least 2, k and the dependence coefficient. With p = (exp(2(kd − C)) − 1)/4ᵏ, the relay capacity is

    2mkd + log(1 + (1 − p)/16)/2.

No gain uses C. The signed construction uses rational gains, independent standard white Gaussian noise, deterministic Borel relay operations and simultaneous transmission and reception. The source and sink are scalar. Each relay can use only earlier observations. The upper bound allows unit expected block power per transmitter. The lower bound caps every word on every trajectory. The maximal-message-error theorem for the latter model uses expurgation.

[Networks.Combined.fixed_pair](lean/Networks/Combined.lean) connects this proof to a proposed noncomputable rank value. It still requires a common graph satisfying two projection properties and a Gaussian comparison on finite input laws. [The proof map](THEOREMS.md) details these obligations and the scope of each other result.

## Suggested abstract wording

> We formalized in Lean the reduction from a scalar interference channel satisfying a dependence bound to a single-message Gaussian relay network. The formal proof establishes the exact capacity formula and preservation of computability. The construction of a noncomputable core satisfying the required bounds remains outside the verified result.

## Reproduce the checks

Use Linux, Python 3, Git and Elan with Lean 4.36.0. The Lean distribution must include leanexport, lean4lean and leanchecker-paranoid. The archive preserves relative package paths. From its extraction directory run

```sh
sha256sum -c SHA256SUMS
cd networks/lean
./verify.sh --private --expect 328764b548b89db68fccbd2d096952a67092e3827970c061cbc7e820142bf491
```

The script uses a private build tree. It builds the local import closure from source, inventories the logical roots, checks the axioms, exports the proof and runs both checkers. See [verification instructions](ops/verify/README.md) and [the receipt index](receipts/replay/snapshot/status.json). The archive includes the required local Lean sources and configuration, without previously built objects, credential files, rented-host tools or the large generated export. External packages are pinned in the Lake manifests.

## Evidence and limits

The final tree has 50 Networks modules. Both fresh builds used the same rented host and pinned third-party cache. They produced byte-identical proof exports. The export contains 2,672 distinct project logical roots. Of these, 1,798 are theorem constants including private and generated declarations. Seven nonlogical compiler helpers appear separately in the inventory. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. The two independent replay procedures check logical soundness. The declaration types and hypotheses determine the scientific claim. A replay of an export alone cannot authenticate its correspondence to locally held sources.

