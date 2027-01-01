# Claims and their Lean statements

The reference is [The uncomputability of Gaussian network capacity](https://doi.org/10.5281/zenodo.25844181). All theorem names below have the prefix `Networks.`. The [selected types](STATEMENTS.md) include all the hypotheses printed by Lean. The accompanying proof can take a different route from the paper. A checked conclusion does not certify every intermediate calculation in the text.

| Claim | Unconditional Lean declaration |
| --- | --- |
| Both main results and the scalar corollary | [Manuscript.main](lean/Networks/Final.lean) |
| Theorem 1, all attainable capacities and one support for positive values | [relay_values, fixed_graph](lean/Networks/TheoremOne.lean) |
| One fixed network of halting degree | [halting_capacity](lean/Networks/TheoremOne.lean) |
| Scalar interference sum capacity | [scalar_range, scalar_values](lean/Networks/TheoremOne.lean) |
| Computably enumerable degrees | [relay_degrees, scalar_degrees](lean/Networks/TheoremOne.lean) |
| Theorem 2, optimal error in bits | [optimal_error](lean/Networks/TheoremTwo.lean) |
| Cut-set oracle, exact formula, finite alphabet and decision promise | [cut_set_obstructions](lean/Networks/TheoremTwo.lean) |

## Channel model

[FullRelayModel](lean/Networks/FullRelayModel.lean) adds the possible direct source-to-sink gain to [RelayModel](lean/Networks/RelayModel.lean). A relay sends a Borel function of its own strictly earlier observations. A level map proves acyclicity. The message is uniform, and the noises at each relay and at the sink are independent standard Gaussian words. The source has no feedback. Codes use deterministic encoders and decoders. The relay converse proved here concerns this operational model.

Rates are in nats per channel use. Dividing by `Real.log 2` gives bits. The functions `capacity` and `averageCapacity` use average message error. The first requires a unit block power bound on every history, the second a unit bound in expectation at each transmitter. [EnumRatesCompose](lean/Networks/EnumRatesCompose.lean) proves that the achievable sets agree. The fixed positive construction uses no direct edge. It also gives the same value with maximal message error under the bound on every trajectory.

## Enumeration and uniformity

* [Enum.uniform_enumeration](lean/Networks/EnumStream.lean) gives computable increasing rational lower bounds in both units. [Enum.network_enumeration](lean/Networks/EnumNetwork.lean) handles precisely the finite gain tables of the approximation algorithm.
* [NoUniform.no_uniform_network](lean/Networks/NoUniformNetwork.lean) and [the result for nats](lean/Networks/NoUniformNats.lean) rule out a partial recursive inverse on every program naming a positive finite limit. The diagonal program observes a proposed integer upper bound for its own limit and raises its output past that bound. The proof uses the [source cut](lean/Networks/CutSource.lean).
* [ICSum.uniform_enumeration](lean/Networks/ICSumUniform.lean) covers scalar interference channels. Each user has a separate message and its own receiver. The error event is failure at any intended receiver. The [power argument](lean/Networks/ICSumPower.lean) addresses the full region. [ICSumSequence](lean/Networks/ICSumSequence.lean) relates it to the common sequence of block lengths used in the paper. [ICSum.no_inverse](lean/Networks/ICSumNoInverse.lean) proves the analogous failure of uniform synthesis.
* The Lean enumeration uses finite error certificates and outer codes with a distance guarantee. This avoids using the paper's finite-code mutual-information identity as a premise.

## Theorem 1 and the scalar corollary

[Manuscript.RangeTheorem](lean/Networks/Manuscript.lean) includes a single support chosen before the requested real or the unit of measurement. The nonzero gains on this support must be strictly positive dyadic rationals. For zero the construction disconnects the sink. The specification separately classifies values among all networks including signed gains and possible direct links.

[Manuscript.halting_capacity](lean/Networks/TheoremOne.lean) concerns a single fixed network. The weights are 4⁻⁽ⁿ⁺¹⁾ for programs numbered from zero in [Mathlib's enumeration](lean/Networks/Digits.lean) on input zero. Renumbering the halting set can change the real. The [degree calculation](lean/Networks/Degree.lean) and [converse via the lower cut](lean/Networks/CutDegree.lean) use oracle reductions and arbitrarily precise rational names.

[Manuscript.scalar_values](lean/Networks/TheoremOne.lean) fixes the number of users before the target value. [ICSumDegrees](lean/Networks/ICSumDegrees.lean) also gives the version with programs printing lower bounds and the degree classification.

The following results explain the construction and some related generalizations.

1. [The seed equations](lean/Networks/SeedEffective.lean) use a polynomial-time operator test and a circuit representation. [The matrix argument](lean/Networks/MatrixRealizes.lean) converts a finite printing program into the required stability and approximation properties. [The counter program](lean/Networks/MatrixCompilePlan.lean) prints the operator tests at the widths used by [the rank construction](lean/Networks/MatrixTheorem.lean). The proof uses real matrices and a checked operator test from [the pinned BCS sources](ops/verify/README.md).
2. [DoveAffine](lean/Networks/DoveAffine.lean) and [PackingBody](lean/Networks/PackingBody.lean) convert a matrix presentation into finite questions and a graph. The selected measurements approach the specified ranks. Only the stated directions of the support bound are used.
3. [PriceGrid](lean/Networks/PriceGrid.lean) connects the graph to operational scalar interference codes. The [Gaussian comparison](lean/Networks/HeatInterface.lean) is formulated for finite word laws. [Heat.comparison](lean/Networks/HeatComparison.lean) proves it. The two applications use [quantization](lean/Networks/CoreKL.lean) to obtain the required numerical inequalities for arbitrary inputs. This leaves the more general standalone statement of the manuscript outside the claim of verification. The proofs use a degree bound in each direction and allow reciprocal arcs. The manuscript orients a simple graph once. In the [replacement step](lean/Networks/HeatReplaceResidualAssembly.lean), a common independent Gaussian pad preserves the displacement between the two observations and permits isotropic Gaussian contraction.
4. [ExactEffective](lean/Networks/ExactEffective.lean) gives the analytic relay response and its effect on computability. [ExactJoint](lean/Networks/ExactJoint.lean) gives a common choice for the specified extra branch and its removal. [RangePhysical](lean/Networks/RangePhysical.lean) and [ICSumRange](lean/Networks/ICSumRange.lean) give the two numerical selections.

## Theorem 2

The [upper algorithm](lean/Networks/AbstractUpper.lean) takes one finite rational description. Its error bound uses the smaller of the node count and the rounded-up logarithmic bound. It works under both power constraints. The proof uses the [ordinary cut-set converse](lean/Networks/CutSetEstimate.lean), an [operational Gaussian noisy network code](lean/Networks/NoisyGaussianCoding.lean) and [computable determinant estimates](lean/Networks/CutAlgorithmComplete.lean).

The [lower bound](lean/Networks/TheoremTwo.lean) quantifies over all computable positive integer gain ceilings and all minimum sizes. A single positive rational coefficient works simultaneously. The [hard family](lean/Networks/PackingEffectiveGraph.lean) uses a checked sixteen-answer game and 33 slots per clique. The preprint uses four answers and nine slots. The numerical constants can differ. The [banked construction](lean/Networks/GapAugModel.lean) preserves the specified size and gain ceiling. [GapCutAgreement](lean/Networks/GapCutAgreement.lean) identifies the actual cut-set value.

[AbstractLower](lean/Networks/AbstractLower.lean) gives the linear and logarithmic cases. The unit-ceiling instances share a [fixed finite alphabet](lean/Networks/FixedPalette.lean). [AbstractFormula](lean/Networks/AbstractFormula.lean) allows a finite exact expression for the cut-set value as input. [GapOracle](lean/Networks/GapOracle.lean) treats adaptive precision queries to an oracle for that value.

