import Networks.NoisyCoverGaussian

/-! A relay changes its centered proposal to the conditional reproduction law.
Both the observation noise and the quantization noise have variance one. -/

noncomputable section

namespace Networks.NoisyScore

open MeasureTheory ProbabilityTheory NoisyCover
open scoped ENNReal NNReal

/-- Here `m` is the signal with the self-interference term removed, and `z`
is the reproduction stored in the relay table after the same subtraction. -/
def relayScore (v : ℝ≥0) (m z : ℝ) : ℝ :=
  gaussianCompressionScore v z (z - m) - gaussianCompressionScore 2 (z - m) (z - m)

theorem relayScore_eq (v : ℝ≥0) (m z : ℝ) :
    relayScore v m z =
      Real.log (v : ℝ) / 2 - Real.log 2 / 2 + z^2 / (2 * v) - (z - m)^2 / 4 := by
  simp only [relayScore, gaussianCompressionScore, NNReal.coe_ofNat]
  ring

theorem measurable_relayScore {Ω : Type*} [MeasurableSpace Ω] (v : ℝ≥0)
    {m z : Ω → ℝ} (hm : Measurable m) (hz : Measurable z) :
    Measurable fun ω => relayScore v (m ω) (z ω) :=
  (measurable_gaussianCompressionScore v hz (hz.sub hm)).sub
    (measurable_gaussianCompressionScore 2 (hz.sub hm) (hz.sub hm))

theorem gaussianPDF_mul_relayScore {v : ℝ≥0} (hv : v ≠ 0) (m z : ℝ) :
    gaussianPDF 0 v z * ENNReal.ofReal (Real.exp (relayScore v m z)) =
      gaussianPDF m 2 z := by
  let c := gaussianCompressionScore 2 (z - m) (z - m)
  have hc : ENNReal.ofReal (Real.exp c) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  apply (ENNReal.mul_left_inj hc ENNReal.ofReal_ne_top).mp
  rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show relayScore v m z + c = gaussianCompressionScore v (z - 0) (z - m) by
      simp only [relayScore, c, sub_add_cancel, sub_zero],
    gaussianPDF_mul_compressionLikelihood hv 0 m z]
  exact (gaussianPDF_mul_compressionLikelihood (v := 2) (by norm_num) m m z).symm

theorem withDensity_exp_relayScore {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) :
    (gaussianReal 0 v).withDensity (fun z => ENNReal.ofReal (Real.exp (relayScore v m z))) =
      gaussianReal m 2 := by
  have hm : Measurable fun z => ENNReal.ofReal (Real.exp (relayScore v m z)) :=
    (measurable_relayScore v measurable_const measurable_id).exp.ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero m (by norm_num : (2 : ℝ≥0) ≠ 0),
    ← withDensity_mul volume (measurable_gaussianPDF _ _) hm]
  congr 1
  exact funext (gaussianPDF_mul_relayScore hv m)

theorem lintegral_exp_relayScore {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (relayScore v m z)) ∂gaussianReal 0 v) = 1 := by
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] using
    congrArg (fun μ : Measure ℝ => μ Set.univ) (withDensity_exp_relayScore hv m)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m z : Ω → ℝ} {v : ℝ≥0}

theorem integrable_relayScore (hz : HasLaw z (gaussianReal 0 v) μ)
    (hr : HasLaw (fun ω => z ω - m ω) (gaussianReal 0 2) μ) :
    Integrable (fun ω => relayScore v (m ω) (z ω)) μ := by
  have hp := (hz.memLp (memLp_id_gaussianReal 2)).integrable_sq
  have ht := (hr.memLp (memLp_id_gaussianReal 2)).integrable_sq
  simp_rw [relayScore_eq]
  exact ((integrable_const _).add (hp.div_const _)).sub (ht.div_const _)

omit [IsProbabilityMeasure μ] in
private theorem integral_sq {u : ℝ≥0} {x : Ω → ℝ} (hx : HasLaw x (gaussianReal 0 u) μ) :
    (∫ ω, x ω ^ 2 ∂μ) = u := by
  rw [show (fun ω => x ω ^ 2) = (fun t : ℝ => t ^ 2) ∘ x by rfl, hx.integral_comp (by fun_prop)]
  have h := variance_eq_integral (μ := gaussianReal 0 u) measurable_id.aemeasurable
  simpa [integral_id_gaussianReal, variance_id_gaussianReal] using h.symm

/-- In nats, one relay contributes its covering mean less half a bit. -/
theorem integral_relayScore (hv : v ≠ 0) (hz : HasLaw z (gaussianReal 0 v) μ)
    (hr : HasLaw (fun ω => z ω - m ω) (gaussianReal 0 2) μ) :
    (∫ ω, relayScore v (m ω) (z ω) ∂μ) = Real.log (v : ℝ) / 2 - Real.log 2 / 2 := by
  have hp := (hz.memLp (memLp_id_gaussianReal 2)).integrable_sq
  have ht := (hr.memLp (memLp_id_gaussianReal 2)).integrable_sq
  let c : Ω → ℝ := fun _ => Real.log (v : ℝ) / 2 - Real.log 2 / 2
  have hc : Integrable c μ := integrable_const _
  simp_rw [relayScore_eq]
  change (∫ ω, (c + (fun w => z w ^ 2 / (2 * (v : ℝ))) : Ω → ℝ) ω - (z ω - m ω)^2 / 4 ∂μ) = _
  rw [integral_sub (hc.add (hp.div_const (2 * (v : ℝ)))) (ht.div_const 4),
    integral_add' hc (hp.div_const (2 * (v : ℝ)))]
  unfold c
  rw [integral_const, integral_div, integral_div, integral_sq hz, integral_sq hr]
  simp only [probReal_univ, one_smul, NNReal.coe_ofNat]
  field_simp
  ring

end Networks.NoisyScore
