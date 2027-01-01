import Networks.HeatDensity
import Capacity.NoiseComparison
import Mathlib.MeasureTheory.Group.Measure

/-! Lebesgue densities of nonsingular Gaussian laws and their finite mixtures. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel (Space)
open MeasureTheory ProbabilityTheory Matrix
open Capacity.NoiseComparison (densityMeasure gaussian_density)
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

theorem shift_densityMeasure (a : Space n) {g : Space n → ℝ} (hg : Measurable g) :
    (densityMeasure g).map (fun z => a + z) = densityMeasure (fun z => g (z - a)) := by
  let d : Space n → ℝ≥0∞ := fun z => ENNReal.ofReal (g (z - a))
  have hT : Measurable (fun z : Space n => a + z) := measurable_const.add measurable_id
  have hd : Measurable d := (hg.comp (measurable_id.sub_const a)).ennreal_ofReal
  have he : (densityMeasure g).map (fun z => a + z) = (volume.map (fun z => a + z)).withDensity d := by
    ext s hs
    rw [Measure.map_apply hT hs, densityMeasure, withDensity_apply _ (hT hs),
      withDensity_apply _ hs, setLIntegral_map hs hd hT]
    simp [d, add_sub_cancel_left]
  rw [he, map_add_left_eq_self]
  rfl

theorem map_add_multivariateGaussian_zero (H : Matrix (Fin n) (Fin n) ℝ) (a : Space n) :
    (multivariateGaussian (0 : Space n) H).map (fun z => a + z) =
      multivariateGaussian a H := by
  rw [multivariateGaussian, multivariateGaussian]
  simp only [zero_add]
  rw [Measure.map_map]
  · rfl
  · fun_prop
  · fun_prop

private theorem centered_gaussianDensity {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    Measurable (gaussianDensity H) ∧
    multivariateGaussian 0 H = densityMeasure (gaussianDensity H) := by
  obtain ⟨g, hg, hp, hG, hlog⟩ := gaussian_density hH
  have he : g = gaussianDensity H := by
    funext x
    apply Real.log_injOn_pos (hp x) (gaussianDensity_pos hH x)
    apply neg_injective
    have hq : ⟪H⁻¹.toEuclideanLin x, x⟫ = quadratic H⁻¹ x := by
      rw [real_inner_comm]
      exact inner_toEuclideanCLM H⁻¹ x x
    rw [hlog, hq]
    change _ = -Real.log (gaussianDensity H x)
    rw [log_gaussianDensity hH]
    ring
  exact he ▸ And.intro hg hG

/-- Translating the centered density gives the Gaussian law with mean `m`. -/
theorem gaussianDensity_measure (m : Space n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    volume.withDensity (fun x => ENNReal.ofReal (gaussianDensity H (x - m))) =
      multivariateGaussian m H := by
  obtain ⟨hg, hG⟩ := centered_gaussianDensity hH
  rw [← map_add_multivariateGaussian_zero H m, hG, shift_densityMeasure m hg]
  rfl

theorem gaussianDensity_integral {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (m : Space n) :
    (∫ x, gaussianDensity H (x - m)) = 1 := by
  have hm : Measurable (fun x => gaussianDensity H (x - m)) :=
    (centered_gaussianDensity hH).1.comp (measurable_id.sub_const m)
  have hn : ∀ᵐ x ∂volume, 0 ≤ gaussianDensity H (x - m) :=
    ae_of_all _ fun x => (gaussianDensity_pos hH _).le
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    gaussianDensity_measure m hH, measure_univ, ENNReal.toReal_one]

theorem gaussianDensity_integrable {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (m : Space n) :
    Integrable (fun x => gaussianDensity H (x - m)) :=
  integrable_of_integral_eq_one (gaussianDensity_integral hH m)

/-- The density of the finite mixture gives the weighted sum of its component laws. -/
theorem mixtureDensity_measure {p : Ω → ℝ} (X : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) :
    volume.withDensity (fun y => ENNReal.ofReal (mixtureDensity p X H y)) =
      ∑ ω, ENNReal.ofReal (p ω) • multivariateGaussian (X ω) H := by
  let d := fun ω y => ENNReal.ofReal (gaussianDensity H (y - X ω))
  have hd (ω : Ω) : Measurable (d ω) :=
    ((centered_gaussianDensity hH).1.comp (measurable_id.sub_const (X ω))).ennreal_ofReal
  have he (y : Space n) : ENNReal.ofReal (mixtureDensity p X H y) =
      ∑ ω, ENNReal.ofReal (p ω) * d ω y := by
    unfold mixtureDensity
    rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ =>
      mul_nonneg (hp ω) (gaussianDensity_pos hH _).le)]
    exact Finset.sum_congr rfl fun ω _ => ENNReal.ofReal_mul (hp ω)
  ext s hs
  rw [withDensity_apply _ hs, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  simp_rw [he]
  rw [lintegral_finsetSum _ (f := fun ω y => ENNReal.ofReal (p ω) * d ω y)
    (fun ω _ => measurable_const.mul (hd ω))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [lintegral_const_mul _ (hd ω), smul_apply, smul_eq_mul,
    ← gaussianDensity_measure (X ω) hH, withDensity_apply _ hs]

theorem mixtureDensity_integrable (p : Ω → ℝ) (X : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    Integrable (mixtureDensity p X H) := by
  unfold mixtureDensity
  exact integrable_finsetSum _ fun ω _ => (gaussianDensity_integrable hH (X ω)).const_mul (p ω)

theorem mixtureDensity_integral {p : Ω → ℝ} (X : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (_hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    (∫ y, mixtureDensity p X H y) = 1 := by
  unfold mixtureDensity
  rw [integral_finsetSum _ (fun ω _ => (gaussianDensity_integrable hH (X ω)).const_mul (p ω))]
  simp only [integral_const_mul, gaussianDensity_integral hH, mul_one, hp1]

end Networks.Heat
