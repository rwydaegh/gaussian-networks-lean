import Networks.HeatReplaceTaylor
import Networks.HeatClipLogDet

/-! Integration of the Taylor upper bound under a coupling of observations. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory
open scoped BigOperators ENNReal MatrixOrder

namespace Networks.HeatReplace

open Heat HeatFlow

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The expected score-displacement pairing under a coupling, with the reference
as the second marginal. -/
def scorePairing (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n)
    (z : Space n × Space n) : ℝ :=
  ∑ i, (z.1 - z.2) i * score p X H z.2 i

/-- The Taylor bound integrated against a joint law, before using the entropy
upper bound by cross entropy. -/
theorem crossEntropy_shift_le {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (μ : Measure (Space n × Space n))
    (hact : Integrable (fun z => -Real.log (mixtureDensity p X H z.1)) μ)
    (href : Integrable (fun z => -Real.log (mixtureDensity p X H z.2)) μ)
    (hscore : Integrable (scorePairing p X H) μ)
    (hquad : Integrable (fun z => quadratic H⁻¹ (z.1 - z.2)) μ) :
    (∫ z, -Real.log (mixtureDensity p X H z.1) ∂μ) -
      (∫ z, -Real.log (mixtureDensity p X H z.2) ∂μ) ≤
      (∫ z, scorePairing p X H z ∂μ) + (∫ z, quadratic H⁻¹ (z.1 - z.2) ∂μ) / 2 := by
  have h := integral_mono (hact.sub href) (hscore.add (hquad.div_const 2)) fun z => by
    have ht := neg_log_mixture_shift_le X hH hp hp1 z.2 (z.1 - z.2)
    rw [show z.2 + (z.1 - z.2) = z.1 by abel] at ht
    simpa only [Pi.sub_apply, Pi.add_apply, sub_neg_eq_add, scorePairing] using ht
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub hact href, integral_add hscore (hquad.div_const 2), integral_div] at h
  exact h

private theorem quadratic_inv_le_two_norm_sq {H : CovMatrix n}
    (hH : (1 / 2 : ℝ) • (1 : CovMatrix n) ≤ H) (d : Space n) :
    quadratic H⁻¹ d ≤ 2 * ‖d‖ ^ 2 := by
  have hI : (1 : CovMatrix n).PosDef := Matrix.PosDef.one
  have hi : H⁻¹ ≤ (2 : ℝ) • (1 : CovMatrix n) := by
    have hb := HeatClip.inv_antitone (hI.smul (by norm_num : (0 : ℝ) < 1 / 2)) hH
    rw [HeatClip.inv_smul_pos hI (by norm_num : (0 : ℝ) < 1 / 2),
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, inv_one] at hb
    exact hb
  have hn := (Matrix.le_iff.mp hi).dotProduct_mulVec_nonneg (fun i => d i)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hn
  unfold quadratic
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [dotProduct, pow_two, star_trivial] using sub_nonneg.mp hn

/-- The expected negative log-density increase, with the variance bound used in
Gaussian replacement. -/
theorem crossEntropy_shift_le_norm_sq {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hHlo : (1 / 2 : ℝ) • (1 : CovMatrix n) ≤ H)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (μ : Measure (Space n × Space n))
    (hact : Integrable (fun z => -Real.log (mixtureDensity p X H z.1)) μ)
    (href : Integrable (fun z => -Real.log (mixtureDensity p X H z.2)) μ)
    (hscore : Integrable (scorePairing p X H) μ)
    (hsq : Integrable (fun z => ‖z.1 - z.2‖ ^ 2) μ) :
    (∫ z, -Real.log (mixtureDensity p X H z.1) ∂μ) -
      (∫ z, -Real.log (mixtureDensity p X H z.2) ∂μ) ≤
      (∫ z, scorePairing p X H z ∂μ) + (∫ z, ‖z.1 - z.2‖ ^ 2 ∂μ) := by
  have hquad₀ (z : Space n × Space n) : 0 ≤ quadratic H⁻¹ (z.1 - z.2) :=
    hH.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hquad₁ (z : Space n × Space n) : quadratic H⁻¹ (z.1 - z.2) ≤ 2 * ‖z.1 - z.2‖ ^ 2 :=
    quadratic_inv_le_two_norm_sq hHlo _
  have hquad : Integrable (fun z => quadratic H⁻¹ (z.1 - z.2)) μ := by
    apply (hsq.const_mul 2).mono'
    · apply Continuous.aestronglyMeasurable
      unfold quadratic
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    · exact ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hquad₀ z)] using hquad₁ z
  have hmono := integral_mono hquad (hsq.const_mul 2) hquad₁
  rw [integral_const_mul] at hmono
  linarith [crossEntropy_shift_le X hH hp hp1 μ hact href hscore hquad]

end Networks.HeatReplace
