import Networks.HeatReplaceConstant
import Networks.HeatCrossLocal

/-! The constant score bound with the proved neighborhood prediction estimates. -/

noncomputable section

open scoped BigOperators InnerProductSpace Classical

namespace Networks.HeatReplace

open Heat Posterior Letters.Channel Matrix CoreScore Lupin LupinDiscrete

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

set_option maxHeartbeats 1500000 in
/-- The constant score pairing for the replacement experiment. The vector
`c` is the conditional mean of the relative score, with energy at most `j`. -/
theorem constant_pair_bound (i : V) {s j : ℝ} (hs : 1 / 2 ≤ s)
    (c : Alphabet X.S (i,false) → Space n)
    (hc : power (marginal (fun ω : X.Atom => ω (i,false)) X.q) c ≤ j) :
    let g : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
    let P := (s • 1 + X.C i + physicalT l • X.Z i)⁻¹
    |∑ a, marginal g X.q a * ⟪Real.sqrt (physicalT l) • meanGiven X.q g (X.L i) a,
      P.toEuclideanLin (X.emit (i,false) a) + c a⟫_ℝ| ≤
      (41760 * ((Δ : ℝ) + 2)) *
        (ε * X.Fstar i + Real.sqrt (ε * physicalT l * X.Fstar i * j)) :=
  constant_pair_bound_of_cross X (fun i => X.predictedL2_neighborhood_each i) X.cross_bound i hs c hc

end Networks.HeatReplace
