import Networks.HeatReplaceRegression
import Networks.HeatReplaceLinearCoupling

/-! Pairing the second-order score residual against a displacement. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Letters Letters.Channel
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)

/-- Pair a displacement with the smoothed residual on a coupling.
Only the Gaussian marginal of the base point is required. -/
theorem residual_pair_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {X D : Ω → E} (hX : MeasurePreserving X μ γ) (hD : MemLp D 2 μ)
    {g : E → E} (hg : MemLp g 2 γ) (hmean : (∫ z, g z ∂γ) = 0)
    (horth : ∀ u v : E, (∫ z, ⟪u, g z⟫ * ⟪z, v⟫ ∂γ) = 0) :
    |∫ p, ⟪D p.1, g (a • X p.1 + Real.sqrt (1 - a ^ 2) • p.2)⟫ ∂μ.prod γ| ≤
      a ^ 2 * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂γ) := by
  have hpair := smooth_pair ha ha1 hX hD hg
  rw [hpair]
  have hs := smooth_mem ha ha1 hg
  have he := hX.hasLaw.integral_comp hs.norm.integrable_sq.aestronglyMeasurable
  refine (abs_integral_inner_le_secondMomentRoot hD (hs.comp_measurePreserving hX)).trans ?_
  unfold secondMomentRoot
  simp only [Function.comp_apply] at he ⊢
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (smooth_residual ha ha1 hg hmean horth))
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (pow_nonneg ha.le _) _, show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg a)]
  ring

/-- Averaging the conditional residual bounds costs only the overall displacement
energy and the overall energy of the score residual. -/
theorem weighted_residual_pair_bound_positive {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (μ : I → Measure Ω)
    (hμ : ∀ i, 0 < p i → IsProbabilityMeasure (μ i)) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {X D : I → Ω → E} (hX : ∀ i, 0 < p i → MeasurePreserving (X i) (μ i) γ)
    (hD : ∀ i, 0 < p i → MemLp (D i) 2 (μ i))
    {g : I → E → E} (hg : ∀ i, MemLp (g i) 2 γ)
    (hmean : ∀ i, (∫ z, g i z ∂γ) = 0)
    (horth : ∀ i, ∀ u v : E, (∫ z, ⟪u, g i z⟫ * ⟪z, v⟫ ∂γ) = 0) :
    |∑ i, p i * ∫ q, ⟪D i q.1, g i (a • X i q.1 + Real.sqrt (1 - a ^ 2) • q.2)⟫
        ∂(μ i).prod γ| ≤
      a ^ 2 * Real.sqrt (∑ i, p i * ∫ q, ‖D i q‖ ^ 2 ∂μ i) *
        Real.sqrt (∑ i, p i * ∫ z, ‖g i z‖ ^ 2 ∂γ) := by
  let d (i : I) := p i * ∫ q, ‖D i q‖ ^ 2 ∂μ i
  let r (i : I) := p i * ∫ z, ‖g i z‖ ^ 2 ∂γ
  have hd i : 0 ≤ d i := mul_nonneg (hp i) (integral_nonneg fun _ => sq_nonneg _)
  have hr i : 0 ≤ r i := mul_nonneg (hp i) (integral_nonneg fun _ => sq_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, a ^ 2 * (Real.sqrt (d i) * Real.sqrt (r i)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : 0 < p i
      swap
      · have hz := le_antisymm (le_of_not_gt hi) (hp i)
        simp [d, hz]
      letI : IsProbabilityMeasure (μ i) := hμ i hi
      rw [abs_mul, abs_of_nonneg (hp i)]
      refine (mul_le_mul_of_nonneg_left
        (residual_pair_bound ha ha1 (hX i hi) (hD i hi) (hg i) (hmean i) (horth i)) (hp i)).trans_eq ?_
      dsimp only [d, r]
      rw [Real.sqrt_mul (hp i), Real.sqrt_mul (hp i)]
      have hs := Real.mul_self_sqrt (hp i)
      calc
        _ = Real.sqrt (p i) * Real.sqrt (p i) *
            (a ^ 2 * Real.sqrt (∫ q, ‖D i q‖ ^ 2 ∂μ i) *
              Real.sqrt (∫ z, ‖g i z‖ ^ 2 ∂γ)) := by rw [hs]
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.sum_sqrt_mul_sqrt_le Finset.univ hd hr) (sq_nonneg _)

/-- The same bound when all conditional laws are probability measures. -/
theorem weighted_residual_pair_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (μ : I → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {X D : I → Ω → E} (hX : ∀ i, MeasurePreserving (X i) (μ i) γ)
    (hD : ∀ i, MemLp (D i) 2 (μ i))
    {g : I → E → E} (hg : ∀ i, MemLp (g i) 2 γ)
    (hmean : ∀ i, (∫ z, g i z ∂γ) = 0)
    (horth : ∀ i, ∀ u v : E, (∫ z, ⟪u, g i z⟫ * ⟪z, v⟫ ∂γ) = 0) :
    |∑ i, p i * ∫ q, ⟪D i q.1, g i (a • X i q.1 + Real.sqrt (1 - a ^ 2) • q.2)⟫
        ∂(μ i).prod γ| ≤
      a ^ 2 * Real.sqrt (∑ i, p i * ∫ q, ‖D i q‖ ^ 2 ∂μ i) *
        Real.sqrt (∑ i, p i * ∫ z, ‖g i z‖ ^ 2 ∂γ) :=
  weighted_residual_pair_bound_positive p hp μ (fun _ _ => inferInstance) ha ha1
    (fun i _ => hX i) (fun i _ => hD i) hg hmean horth

end Networks.HeatReplace
