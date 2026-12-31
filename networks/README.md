# Noncomputable capacities of Gaussian networks

This is a partial Lean formalization of the manuscript. **Both headline results still have open hypotheses.** The proof of the operational transfer for the related signed network is complete under its stated interference-channel assumptions.

[Manuscript correspondence](PAPER.md) · [Earlier signed construction](THEOREMS.md) · [Printed statements and axioms](STATEMENTS.md) · [Formal conclusions](lean/Networks/Paper.lean) · [Verification guide](ops/verify/README.md)

## Reading the results

* [Combined.transfer](lean/Networks/Combined.lean) starts with a unit-power interference channel, an achievable vector with each coordinate at most half a bit, and a bound on the benefit of dependence. It constructs a fixed rational scalar relay network, proves its exact capacity and proves equivalence of computability. The wiring may depend on the dependence price.
* [Range.nominal_range](lean/Networks/RangeTransfer.lean) derives the positive fixed-wiring conclusion from two inputs, a family of interference channels and physical receiver lemmas. [Paper](lean/Networks/Paper.lean) identifies the additional assumption needed for the converse.
* [GapCore.no_direct_linear_eligible_tables](lean/Networks/GapEligible.lean) gives a conditional obstruction to a linear-error algorithm on explicitly serialized networks. The gain-dependent result requires further steps.

## Checks

Two separately built source trees produced byte-identical exports. Both used the same compiler host and pinned third-party package cache. The verification covered 197 Networks modules with 9,289 logical roots, including 5,971 theorem constants. These counts include generated and private declarations. Lean4Lean checked 106,475 declarations including dependencies. Lean's reference kernel accepted the same export. The published counts refer to the two builds and replays on the same host. An extra local replay is separate.

The only transitive axioms in the export were `propext`, `Classical.choice` and `Quot.sound`. Mathematical hypotheses appear in theorem types. A short axiom list does not discharge those hypotheses.

[Declaration inventory](receipts/wave2/snapshot/inventory.txt) · [Build comparison](receipts/wave2/snapshot/rebuild.json) · [Audit](receipts/wave2/snapshot/summary.json) · [Module status](receipts/wave2/snapshot/status.json)

## Rebuild

Use Linux with Elan, Lean 4.36.0, Git, Python 3 and GNU time. The Lean distribution must include leanexport, lean4lean and leanchecker-paranoid. From the repository root run

```sh
sha256sum --quiet -c SHA256SUMS
cd networks/lean
./verify.sh --private --expect e5a5883aaa8d7258e97e1996e092b5e3510ec91e950d2fddb7c6dcc1e3978688
```

Local imports are rebuilt from source. The tool fetches the pinned LIN-MIP-RE dependency, applies the recorded changes and verifies the hashes of 1,174 generated files. The archive excludes the upstream source distribution, binary caches and generated proof export. See [the guide](ops/verify/README.md) for the offline archive option.

For the build comparison, [wave_build.py](ops/verify/wave_build.py) was staged as `clean-build.py`. Each build used its own [prerequisite compilation](receipts/wave2/snapshot/preparation.json). The [separate replay script](ops/verify/imported.py) and [isolation wrapper](ops/verify/isolated.py) document how the transported proof is checked on Linux. For a fresh verification use the command above. It needs no rental account or previous export.

The [earlier signed checkpoint](https://github.com/rwydaegh/gaussian-networks-lean/tree/45e2318311091048cf990cd19ab446392cb25727) has its own manifest and replay receipts.
