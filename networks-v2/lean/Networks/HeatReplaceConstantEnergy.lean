import Networks.RangeHeatEnergy
import Networks.HeatReplaceConstant
import Networks.HeatReplaceConstantCoupling

/-! The squared norm of the constant score component is bounded by the
Fisher excess of the actual finite mixture. -/

noncomputable section

open scoped BigOperators InnerProductSpace Classical

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Heat HeatFlow HeatPosterior Posterior Letters.Channel Matrix
  CoreScore Lupin LupinDiscrete

variable {Ω U : Type*} [Fintype Ω] [Fintype U] {n : ℕ}

private theorem norm_integral_sq_le {β : Type*} [MeasurableSpace β]
    {μ : Measure β} [IsProbabilityMeasure μ] {f : β → Space n} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := variance_nonneg (fun x => ‖f x‖) μ
  rw [variance_eq_sub hf.norm] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
    (sub_nonneg.mp h)

/-- The constant relative-score coefficient at one Gaussian mixture center. -/
def relativeScoreConstant (p : Ω → ℝ) (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (P : CovMatrix n) (a : Space n) : Space n :=
  ∫ z, relativeScore p X H P (a + covarianceSqrtEquiv hH z) ∂stdGaussian (Space n)

theorem power_relativeScoreConstant_le_fisher (p : Ω → ℝ) (hp : p ∈ simplex Ω)
    (g : Ω → U) (A : U → Space n) (hA : mean p (A ∘ g) = 0)
    {H : CovMatrix n} (hH : H.PosDef) :
    let Y := A ∘ g
    let K := H + covariance p Y
    power (marginal g p) (relativeScoreConstant p Y hH K⁻¹ ∘ A) ≤ relativeFisher p Y H K := by
  intro Y K
  have hK : K.PosDef := hH.add_posSemidef (covariance_posSemidef p Y hp.1)
  have hc (i j : Fin n) : (∫ y, mixtureDensity p Y H y * y i * y j) = K i j := by
    simpa only [K, mul_assoc, Matrix.add_apply, add_comm] using
      mixtureDensity_second_moment Y hH hp.2 hA i j
  have hm := relativeScore_energy Y hH hp.1 hp.2 hK hc
  change (∑ a, marginal g p a * ‖relativeScoreConstant p Y hH K⁻¹ (A a)‖ ^ 2) ≤ _
  rw [marginal_sum_mul p g (fun a => ‖relativeScoreConstant p Y hH K⁻¹ (A a)‖ ^ 2), ← hm]
  apply Finset.sum_le_sum
  intro ω _
  exact mul_le_mul_of_nonneg_left
    (norm_integral_sq_le (relativeScore_memLp Y hH hp.1 hp.2 K⁻¹ (Y ω))) (hp.1 ω)

set_option maxHeartbeats 1500000 in
/-- Specialization of the score-mean energy bound to the reference experiment
and its Fisher excess `(X.vertex i α β).j u`. -/
theorem experiment_relativeScoreConstant_energy {V : Type} [Fintype V] [DecidableEq V]
    {Δ : ℕ} {ε T : ℝ} {l : Links} (X : Experiment V n Δ ε l T) (i : V) (α β u : ℝ)
    (hH : (replacementNoise (physicalR l) (physicalT l) (X.Z i) u).PosDef) :
    let g : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
    let K := (physicalR l + u) • 1 + X.C i + physicalT l • X.Z i
    let c := relativeScoreConstant X.q (X.A i) hH K⁻¹ ∘ X.emit (i,false)
    power (marginal g X.q) c ≤ (X.vertex i α β).j u := by
  intro g K c
  have hr : replacementNoise (physicalR l) (physicalT l) (X.Z i) u + covariance X.q (X.A i) = K := by
    change ((physicalR l + u) • 1 + physicalT l • X.Z i) + X.C i = K
    dsimp only [K]
    abel
  have hb := power_relativeScoreConstant_le_fisher X.q X.hq g (X.emit (i,false)) (X.A_centered i) hH
  change power (marginal g X.q)
    (relativeScoreConstant X.q (X.A i) hH
      (replacementNoise (physicalR l) (physicalT l) (X.Z i) u + covariance X.q (X.A i))⁻¹
        ∘ X.emit (i,false)) ≤
    relativeFisher X.q (X.A i) (replacementNoise (physicalR l) (physicalT l) (X.Z i) u)
      (replacementNoise (physicalR l) (physicalT l) (X.Z i) u + covariance X.q (X.A i)) at hb
  rw [hr] at hb
  exact hb

set_option maxHeartbeats 1500000 in
/-- Bound the constant projection of the score against the actual replacement
displacement. The two noise marginals need only be independent of the sender label. -/
theorem integral_constant_score_le_of_cross {V Γ : Type} [Fintype V] [DecidableEq V]
    [MeasurableSpace Γ] {Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T) (hp : X.CrossPredictions (12 * ((Δ : ℝ) + 2)))
    (hcross : X.Cross (41760 * ((Δ : ℝ) + 2))) (i : V) (α β u : ℝ) (hu : 0 ≤ u)
    (hH : (replacementNoise (physicalR l) (physicalT l) (X.Z i) u).PosDef)
    {μ : Measure Γ} {ω : Γ → X.Atom} (hω : Measurable ω) (hmap : μ.map ω = law X.q)
    {Z G : Γ → Space n} (hZ : Measurable Z) (hG : Measurable G)
    {νZ νG : Measure (Space n)} [IsFiniteMeasure νZ] [IsFiniteMeasure νG]
    (hmapZ : μ.map (fun x => (ω x (i,false), Z x)) =
      ((law X.q).map (fun a : X.Atom => a (i,false))).prod νZ)
    (hmapG : μ.map (fun x => (ω x (i,false), G x)) =
      ((law X.q).map (fun a : X.Atom => a (i,false))).prod νG)
    (hZi : Integrable id νZ) (hGi : Integrable id νG)
    (hZ₀ : (∫ z, z ∂νZ) = 0) (hG₀ : (∫ z, z ∂νG) = 0) :
    let P := ((physicalR l + u) • 1 + X.C i + physicalT l • X.Z i)⁻¹
    let c := relativeScoreConstant X.q (X.A i) hH P
    |∫ x, ⟪Real.sqrt (physicalT l) • X.L i (ω x) + Z x - G x,
      P.toEuclideanLin (X.A i (ω x)) + c (X.A i (ω x))⟫_ℝ ∂μ| ≤
      (41760 * ((Δ : ℝ) + 2)) *
        (ε * X.Fstar i + Real.sqrt (ε * physicalT l * X.Fstar i * (X.vertex i α β).j u)) := by
  intro P c
  let g : X.Atom → Alphabet X.S (i,false) := fun a => a (i,false)
  let r := Real.sqrt (physicalT l)
  let v (a : Alphabet X.S (i,false)) := P.toEuclideanLin (X.emit (i,false) a) + c (X.emit (i,false) a)
  have hs : 1 / 2 ≤ physicalR l + u := by linarith only [X.reg.r_lo, hu]
  have hi := integral_constant_pair_of_maps hω X.hq hmap g (X.L i) r v hZ hG
    hmapZ hmapG hZi hGi hZ₀ hG₀
  change |∫ x, ⟪r • X.L i (ω x) + Z x - G x, v (g (ω x))⟫_ℝ ∂μ| ≤ _
  rw [hi, ← constant_pair_eq X.q X.hq.1 g (X.L i) v r]
  exact constant_pair_bound_of_cross X hp hcross i hs (c ∘ X.emit (i,false))
    (experiment_relativeScoreConstant_energy X i α β u hH)

end Networks.HeatReplace
