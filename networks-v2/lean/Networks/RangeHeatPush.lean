import Networks.HeatTransportKnothe
import Networks.HeatDensityNormalize

/-! Change of variables from Lebesgue densities to standard Gaussian integrals. -/

namespace Networks.HeatFlow

open Letters.Channel (Space)
open MeasureTheory ProbabilityTheory
open Heat (covarianceSqrtEquiv)
open scoped ENNReal

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}

private theorem measurable_gaussianShift (hH : H.PosDef) (z : Space n) :
    Measurable (fun x => z + covarianceSqrtEquiv hH x) :=
  measurable_const.add (covarianceSqrtEquiv hH).continuous.measurable

private theorem measurable_shifted_density (z : Space n) :
    Measurable (fun y : Space n => ENNReal.ofReal (Heat.gaussianDensity H (y - z))) :=
  ((Heat.contDiff_gaussianDensity H 0).continuous.measurable.comp
    (measurable_id.sub_const z)).ennreal_ofReal

/-- The affine image of the standard Gaussian has the shifted Lebesgue density. -/
theorem gaussian_shift_map (hH : H.PosDef) (z : Space n) :
    Measure.map (fun x => z + covarianceSqrtEquiv hH x) (stdGaussian (Space n)) =
      volume.withDensity (fun y => ENNReal.ofReal (Heat.gaussianDensity H (y - z))) := by
  rw [Heat.gaussianDensity_measure z hH]
  simp only [multivariateGaussian, Heat.covarianceSqrtEquiv_apply]

theorem gaussian_shift_integrable_iff (hH : H.PosDef) (z : Space n) {f : Space n → ℝ}
    (hf : Measurable f) :
    Integrable (fun y => Heat.gaussianDensity H (y - z) * f y) ↔
      Integrable (fun x => f (z + covarianceSqrtEquiv hH x)) (stdGaussian (Space n)) := by
  have hmap := integrable_map_measure (μ := stdGaussian (Space n)) hf.aestronglyMeasurable
    (measurable_gaussianShift hH z).aemeasurable
  rw [gaussian_shift_map hH z,
    integrable_withDensity_iff_integrable_smul' (measurable_shifted_density z)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hmap
  simpa only [ENNReal.toReal_ofReal (Heat.gaussianDensity_pos hH _).le, smul_eq_mul,
    Function.comp_def] using hmap

theorem gaussian_shift_integral (hH : H.PosDef) (z : Space n) {f : Space n → ℝ}
    (hf : Measurable f) :
    (∫ y, Heat.gaussianDensity H (y - z) * f y) =
      ∫ x, f (z + covarianceSqrtEquiv hH x) ∂stdGaussian (Space n) := by
  rw [← integral_map (measurable_gaussianShift hH z).aemeasurable hf.aestronglyMeasurable,
    gaussian_shift_map hH z,
    integral_withDensity_eq_integral_toReal_smul (measurable_shifted_density z)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Heat.gaussianDensity_pos hH _).le, smul_eq_mul]

end Networks.HeatFlow
