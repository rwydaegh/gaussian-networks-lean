# Which claims have been checked?

This map follows the manuscript *A Gaussian relay network with uncomputable capacity*. The formalization is partial. In particular, **neither main theorem is established without additional mathematical hypotheses**. All names below start with `Networks.`. Clicking a module opens the actual Lean statements.

## Operational model

[RelayModel](lean/Networks/RelayModel.lean) has a single source, one uniform message, finitely many scalar relays in an acyclic order and one sink. Each relay uses only its own earlier observations. Noise is independent, standard Gaussian. Gains are rational. The sink receives signals only from relays. This excludes a direct source-to-sink edge, which the general manuscript model allows. The constructions use this restricted class. A converse for the full manuscript needs the more general model.

The quantity `capacity` uses a block energy bound at every history and average message error. The quantity `averageCapacity` uses expected block energy at each transmitter. Rates in these definitions are in nats per use. Division by `Real.log 2` converts them to bits.

## Possible capacities

[Paper.lean](lean/Networks/Paper.lean) contains three implications for the operational relay model. The number of terminals and the pattern of nonzero gains in the positive construction are chosen before the target value. Gains may depend on the target. For zero the construction disconnects the destination.

| Theorem | Conclusion | Inputs still required |
|---|---|---|
| `Paper.halting_instance` | One fixed network whose capacity in bits is the stated weighted halting sum, with its Turing degree | `Range.CoreFamily` and `Range.RelayInputs` for one positive finite k |
| `Paper.capacity_range_iff` | A real is a capacity in bits exactly when it is nonnegative and left-c.e. | The same two inputs and `Paper.OperationalEnumeration` |
| `Paper.degree_classification` | The degrees of capacities are precisely the c.e. degrees | The two construction inputs and `Paper.EnumerableValues` |

The joint statement [Paper.range_and_degrees](lean/Networks/Paper.lean) uses the more detailed [NominalFamily](lean/Networks/RangeTransfer.lean) premise. This supplies power choices and directional control, effective upper approximations on the relevant trial segments, and operational interference estimates at supported points. The theorem [Range.exact_range](lean/Networks/RangeExact.lean) gives the fixed support and positive dyadic gains in nats. [RangeBits](lean/Networks/RangeBits.lean) converts the units. The realization proves equality for expected block power, for a bound on every trajectory and for the latter bound with maximal message error. The converse in [Paper](lean/Networks/Paper.lean) uses the per-trajectory model. Its pointwise enumeration premise is weaker than a uniform procedure taking arbitrary rational network data.

The unresolved premises have mathematical content.

* **Core family.** For arbitrarily small scales, exhibit a common gain pattern with the prescribed rate curve, controlled slopes and uniform upper approximations for the numerical search. At the selected points prove simultaneous achievability and a bound on the benefit of dependence. The clock, polynomial, graph and Gaussian estimates are only partially connected to this condition.
* **Positive relay realization.** Build the local codes and derive the information bounds from arbitrary codes for the positive-gain network. [Exact.exact_transfer](lean/Networks/Exact.lean) establishes calibration and the conclusion under its physical inputs. The earlier [signed transfer](lean/Networks/Combined.lean) constructs its local codes and proves the full relay converse given the priced core. It permits a negative gain and can increase the number of copies with the dependence price.
* **Enumeration.** Establish lower enumeration from the physical network. The finite-table density proof, outer coding argument and passage from rational network descriptions are still needed. The converse must also cover expected power.

The halting sum uses [Lean's enumeration of partial recursive programs](lean/Networks/Digits.lean) on input zero. Index n starts at zero and receives weight 4⁻⁽ⁿ⁺¹⁾. A different numbering in the manuscript can change the real value. The degree statement is invariant for the usual complete halting sets.

Independently of these inputs, [Degree](lean/Networks/Degree.lean) and [CutDegree](lean/Networks/CutDegree.lean) prove that the weighted halting sum has halting degree and that left-c.e. real numbers have exactly the c.e. degrees. [Range](lean/Networks/Range.lean) proves the numerical selection step for the nine-coordinate body under explicit regularity and approximation conditions.

The paper also gives the range of sum capacities for scalar interference channels with a fixed number of users. The separate scalar link and the specialization of the response to the identity still need to be joined to the operational sum-capacity proof. The relay theorem alone does not establish that corollary.

## Approximation error

[GapOperational](lean/Networks/GapOperational.lean) proves the two operational bounds for the direct network from graph and Gaussian score hypotheses. [GapEligible](lean/Networks/GapEligible.lean) applies them to serialized rational gain tables of bounded depth with nonnegative dyadic gains. The threshold is supplied in the theorem. The family has to meet that threshold. The conclusion excludes a partially recursive estimator of expected-power capacity in bits that halts and satisfies the stated linear guarantee on every eligible table above it.

The effective family still has to be produced. In particular, [UniformCore](lean/Networks/GapHeadline.lean) requires the halting and nonhalting projection alternatives and a uniform finite-law score bound. [DirectAccess](lean/Networks/GapEncoding.lean) supplies computable access to the tables. The direct-network result alone does not give the full gain-dependent theorem. [GapScale](lean/Networks/GapScale.lean) and [GapDecision](lean/Networks/GapDecision.lean) establish the scale arithmetic and decision reduction under their respective hypotheses. The missing steps include the full operational transfer with banks and padding, the cut-set equality for the constructed family, the reduction when the estimator has access to a cut-set oracle, and the general noisy-network-coding upper guarantee. [CutUpper](lean/Networks/CutUpper.lean) checks the covariance determinant estimate used by that guarantee.

## How to read the component proofs

The [graph proof](lean/Networks/Graph.lean) now derives the anchor bound and exact witnesses of the signed construction for a finite question test with the stated soundness and exact approximation properties. This result uses a single selected answer and multiple copies of its readout. The manuscript also needs a vector of selected answers with vanishing losses.

[Clock estimates](lean/Networks/MatrixClock.lean), [polynomial relations](lean/Networks/Dove.lean), [finite posterior decompositions](lean/Networks/Posterior.lean) and [heat estimates](lean/Networks/LupinDraft.lean) address individual steps. The existence of such lemmas does not imply that their inputs have been supplied by the preceding construction. The final declaration inventory records theorem types, including hypotheses.


