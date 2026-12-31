# Gaussian networks in Lean

[Verified results](networks/README.md) · [Theorem map](networks/THEOREMS.md) · [Combined proof](networks/lean/Networks/Combined.lean) · [Rebuild and replay](networks/ops/verify/README.md)

The 50-module checkpoint proves the signed scalar relay transfer, the reduction from three explicit graph and Gaussian hypotheses, and supporting results. It does not prove the full manuscript or the existence of the required hard core.

Two clean builds produced identical exports. Lean4Lean checked 68,482 declarations. The Lean reference kernel accepted the same export. Both checks ran again locally on the downloaded proof. See the [rebuild comparison](networks/receipts/replay/snapshot/rebuild.json) and [local audit](networks/receipts/replay/snapshot/local-summary.json).

To rebuild, start at the repository root with the dependencies in the [verification guide](networks/README.md).

```sh
sha256sum -c --quiet SHA256SUMS
cd networks/lean
./verify.sh --private --expect 328764b548b89db68fccbd2d096952a67092e3827970c061cbc7e820142bf491
```
