# Gaussian networks in Lean

This repository verifies selected results from *A Gaussian relay network with uncomputable capacity*. **Both headline theorems remain partially formalized.**

[Scope and assumptions](networks/PAPER.md) · [Verification results](networks/README.md) · [Theorem statements](networks/lean/Networks/Paper.lean) · [Build guide](networks/ops/verify/README.md)

[Networks.Combined.transfer](networks/lean/Networks/Combined.lean) proves an operational reduction for a related scalar relay network with gains of both signs. It assumes unit power, achievable rates of at most half a bit each and a bound on the benefit of dependence. The number of copies can depend on that bound.

The 197-module snapshot includes conditional results for fixed positive wiring, computability degrees and approximation error. Two clean builds on the same host gave [identical exports](networks/receipts/wave2/snapshot/rebuild.json). [Lean4Lean](networks/receipts/wave2/snapshot/lean4lean.txt) checked 106,475 declarations including dependencies. The [Lean reference kernel](networks/receipts/wave2/snapshot/paranoid.txt) accepted the same export. Both checks also passed on a second machine.

Run the following commands at the repository root with the prerequisites in the build guide.

```sh
sha256sum --quiet -c SHA256SUMS
cd networks/lean
./verify.sh --private --expect e5a5883aaa8d7258e97e1996e092b5e3510ec91e950d2fddb7c6dcc1e3978688
```
