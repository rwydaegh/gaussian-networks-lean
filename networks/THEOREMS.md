# Earlier signed construction and related targets

This page describes the original 50-module checkpoint. For subsequent proofs, see [the manuscript correspondence](PAPER.md).

All rates below are in nats per channel use. One bit is log(2). Every Lean name below is in the Networks namespace.

| Research target | Checked statement and scope |
|---|--- |
| One rational vector channel of halting degree | [Vector.support_information](lean/Networks/Vector.lean) identifies each nonnegatively weighted support with a supremum over finite independent codebooks of arbitrary length. The fixed hard matrices and the matching information inequality are missing. |
| Degrees and attainable values | [quarterSum_ce_degree and quarterSum_degree](lean/Networks/Degree.lean) give left-c.e. real numbers of the specified c.e. degrees and an explicit halting example. These results concern weighted sums. The capacity spectrum requires realization and an effective upper classification. |
| One bit and unique optimal allocation | [Vector.oneBit_iff](lean/Networks/Vector.lean) gives an equivalent finite-codebook condition. The hard split, near-equality estimate and matching sequences for a concrete channel are open. |
| Noncomputable region | [Region](lean/Networks/Region.lean) recovers rational supports and a unique maximizing pair from finite Hausdorff names. [RegionVector](lean/Networks/RegionVector.lean) applies this to the operational model. The one-sided channel with computable ordinary sum and hard support still requires both specific estimates. |
| Scalar interference channel | [CoreScore](lean/Networks/CoreScore.lean) and [Combined.fixed_pair](lean/Networks/Combined.lean) give a conditional unit-power example. Equal direct gains and arbitrarily weak incoming interference remain separate, open constructions. |
| One scalar relay network | [Combined.transfer](lean/Networks/Combined.lean) establishes the full operational reduction. [Combined.fixed_pair](lean/Networks/Combined.lean) applies it subject to the three inputs below. |
| Universal realization | No proof of realization of every nonnegative left-c.e. real on one fixed topology. The signed transfer can choose the number of copies after the core is fixed. It does not supply the required uniform topology or the positive dyadic variant. |

## What remains for the fixed scalar network

Supply a finite layout G, a noncomputable real u strictly between zero and one and a nonnegative finite constant K. The **same** G and u must satisfy all three conditions. The number N of anchors must exceed one.

1. [AnchorBound](lean/Networks/CoreScore.lean) bounds the normalized overlap of each designated answer and its anchor by u times the anchor rank plus K times the total squared projection residual. K is independent of matrix dimension.
2. [Approaches](lean/Networks/CoreLower.lean) supplies finite zero-edge-overlap witnesses approaching u. Every old rank is 1/N and every readout rank is v/N for the same v approaching u. The Lean proof uses a separate readout per anchor. Identifying all these readouts would force a zero projection. The single-readout research variant needs its own argument.
3. [ComparisonWindow](lean/Networks/CoreScore.lean) fixes the rational link parameters, a positive edge penalty and a positive calibration window before selecting the two rational splits. For each permitted split, one finite coefficient must bound the entropy score of every finitely supported joint word law of every positive length with finite total correlation and expected block energy at most the block length for each sender by a projection reward plus the coefficient times total correlation.

No axiom asserts any of these facts. They appear in the theorem type. [Window](lean/Networks/Window.lean), [Packed](lean/Networks/Packed.lean), [Gram](lean/Networks/Gram.lean), [Stack](lean/Networks/Stack.lean) and [Register](lean/Networks/Register.lean) prove parts of the proposed route from games to projections. The missing steps include an effective fixed controller, stable matrix simulation at all levels, exact witnesses, and conversion to this graph. The library's previous varying-dimension theorem does not supply these steps. [Posterior](lean/Networks/Posterior.lean) and [Binary](lean/Networks/Binary.lean) address parts of a decomposition by a public variable. They do not prove the full decomposition or the subsequent analytic comparison.

## How to inspect the transfer

* [CoreModel](lean/Networks/CoreModel.lean) fixes independent messages, marginal label experiments and a joint error criterion. [CoreKL](lean/Networks/CoreKL.lean) extends the entropy estimate to general laws and labels. [ProjectedAWGN](lean/Networks/ProjectedAWGN.lean) and [ProjectionBasis](lean/Networks/ProjectionBasis.lean) justify the projected Gaussian coding step.
* [RelayModel](lean/Networks/RelayModel.lean) specifies a finite, acyclic, rational network, the product noise law and strict causality. [Topology](lean/Networks/Topology.lean) fixes the signed wiring. [RelayTheorem](lean/Networks/RelayTheorem.lean) establishes the upper bound for actual codes. [Accounting](lean/Networks/Accounting.lean) and [Parity](lean/Networks/Parity.lean) contain the information inequalities and optimization.
* [LocalBooks](lean/Networks/LocalBooks.lean) supplies the fixed gains and local codes. [Lower](lean/Networks/Lower.lean) builds the pipeline. [Restriction](lean/Networks/Restriction.lean) selects exact message sizes at a sufficiently long reliable core length. Repeating a fixed noisy code without additional coding would not yield vanishing joint error.
* [Maximal](lean/Networks/Maximal.lean) proves expurgation for the single-message peak-power model. [Readout](lean/Networks/Readout.lean) and [Inverse](lean/Networks/Inverse.lean) use computable rational Cauchy names with error at most 2⁻ⁿ. Their conclusions preserve computability of individual reals. Only the weighted-sum results in [Degree](lean/Networks/Degree.lean) and the associated register results assert an oracle degree. A degree claim for the physical capacity requires a relativized transfer.

