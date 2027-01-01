import Networks.NoisyCoverTail
import Mathlib.Probability.Distributions.Gaussian.Real

namespace Networks.NoisyCover

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

/-- The compression log likelihood for test noise of variance one. The arguments are the
candidate's residual from the proposal mean and its residual from the observed output. -/
noncomputable def gaussianCompressionScore (v : ℝ≥0) (proposalResidual testResidual : ℝ) : ℝ :=
  Real.log (v : ℝ) / 2 + proposalResidual ^ 2 / (2 * v) - testResidual ^ 2 / 2

theorem measurable_gaussianCompressionScore {Ω : Type*} [MeasurableSpace Ω]
    (v : ℝ≥0) {P T : Ω → ℝ} (hP : Measurable P) (hT : Measurable T) :
    Measurable fun ω => gaussianCompressionScore v (P ω) (T ω) := by
  unfold gaussianCompressionScore
  fun_prop

theorem gaussianPDF_mul_compressionLikelihood {v : ℝ≥0} (hv : v ≠ 0) (m y z : ℝ) :
    gaussianPDF m v z * ENNReal.ofReal (Real.exp (gaussianCompressionScore v (z - m) (z - y))) =
      gaussianPDF y 1 z := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  have hvPos : (0 : ℝ) < v := by positivity
  have hroot : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.2 hvPos).ne'
  have hnorm : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  unfold gaussianPDFReal gaussianCompressionScore
  simp only [NNReal.coe_one, mul_one]
  rw [Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity), Real.exp_sub, Real.exp_add,
    ← Real.log_sqrt hvPos.le, Real.exp_log (Real.sqrt_pos.2 hvPos)]
  have hcancel : Real.exp (-(z - m) ^ 2 / (2 * v)) * Real.exp ((z - m) ^ 2 / (2 * v)) = 1 := by
    rw [← Real.exp_add, show -(z - m) ^ 2 / (2 * v) + (z - m) ^ 2 / (2 * v) = 0 by ring,
      Real.exp_zero]
  have hexp : Real.exp (-(z - y) ^ 2 / 2) = (Real.exp ((z - y) ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hexp, div_eq_mul_inv]
  field_simp
  simpa only [neg_div] using hcancel

/-- In the Gaussian compression table, the likelihood changes the proposal to the actual
test-channel law for each fixed input mean and observation. -/
theorem gaussianReal_withDensity_compressionLikelihood {v : ℝ≥0} (hv : v ≠ 0) (m y : ℝ) :
    (gaussianReal m v).withDensity
      (fun z => ENNReal.ofReal (Real.exp (gaussianCompressionScore v (z - m) (z - y)))) =
    gaussianReal y 1 := by
  have hm : Measurable fun z => ENNReal.ofReal (Real.exp (gaussianCompressionScore v (z-m) (z-y))) :=
    (measurable_gaussianCompressionScore v (measurable_id.sub_const m)
      (measurable_id.sub_const y)).exp.ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero m hv, gaussianReal_of_var_ne_zero y one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF _ _) hm]
  congr 1
  exact funext (gaussianPDF_mul_compressionLikelihood hv m y)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_gaussianCompressionScore {v : ℝ≥0} {P T : Ω → ℝ}
    (hP : HasLaw P (gaussianReal 0 v) μ) (hT : HasLaw T (gaussianReal 0 1) μ) :
    Integrable (fun ω => gaussianCompressionScore v (P ω) (T ω)) μ := by
  have hp := (hP.memLp (memLp_id_gaussianReal 2)).integrable_sq
  have ht := (hT.memLp (memLp_id_gaussianReal 2)).integrable_sq
  exact ((integrable_const _).add (hp.div_const _)).sub (ht.div_const _)

private theorem gaussianReal_integral_sq_centered (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal 0 v) = v := by
  have h := variance_eq_integral (μ := gaussianReal 0 v) measurable_id.aemeasurable
  simpa [integral_id_gaussianReal, variance_id_gaussianReal] using h.symm

/-- The two Gaussian residuals may be correlated. Their individual second moments determine
the compression score mean. -/
theorem integral_gaussianCompressionScore {v : ℝ≥0} (hv : v ≠ 0) {P T : Ω → ℝ}
    (hP : HasLaw P (gaussianReal 0 v) μ) (hT : HasLaw T (gaussianReal 0 1) μ) :
    (∫ ω, gaussianCompressionScore v (P ω) (T ω) ∂μ) = Real.log (v : ℝ) / 2 := by
  have hp := (hP.memLp (memLp_id_gaussianReal 2)).integrable_sq
  have ht := (hT.memLp (memLp_id_gaussianReal 2)).integrable_sq
  have hsq : ∀ {V : ℝ≥0} {X : Ω → ℝ}, HasLaw X (gaussianReal 0 V) μ →
      (∫ ω, X ω ^ 2 ∂μ) = V := by
    intro V X hX
    rw [show (fun ω => X ω ^ 2) = (fun x : ℝ => x ^ 2) ∘ X by rfl,
      hX.integral_comp (by fun_prop), gaussianReal_integral_sq_centered]
  let c : Ω → ℝ := fun _ => Real.log (v : ℝ) / 2
  let p : Ω → ℝ := fun ω => (P ω)^2 / (2 * v)
  let t : Ω → ℝ := fun ω => (T ω)^2 / 2
  have hc : Integrable c μ := integrable_const _
  have hp' : Integrable p μ := hp.div_const _
  have ht' : Integrable t μ := ht.div_const _
  change (∫ ω, (c + p) ω - t ω ∂μ) = _
  rw [integral_sub (hc.add hp') ht', integral_add' hc hp']
  dsimp only [c, p, t]
  rw [integral_const, integral_div, integral_div, hsq hP, hsq hT]
  simp only [probReal_univ, one_smul, NNReal.coe_one]
  field_simp
  <;> ring

end Networks.NoisyCover
