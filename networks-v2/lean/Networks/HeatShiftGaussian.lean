import Networks.HeatDensityNormalize
import Networks.HeatClipLogDet

/-! The exact relative entropy of two translations of a nondegenerate Gaussian. -/

noncomputable section

namespace Networks.Heat

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open Letters.Channel (Space)
open Capacity.NoiseComparison (densityMeasure gaussian_density)
open scoped ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

theorem multivariateGaussian_shift_ac {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (x y : Space n) :
    multivariateGaussian x H ≪ multivariateGaussian y H := by
  obtain ⟨g, hg, hp, hG, _⟩ := gaussian_density hH
  rw [← map_add_multivariateGaussian_zero H x, ← map_add_multivariateGaussian_zero H y,
    hG, shift_densityMeasure x hg, shift_densityMeasure y hg]
  apply (withDensity_absolutelyContinuous _ _).trans
  exact withDensity_absolutelyContinuous'
    ((hg.comp (measurable_id.sub_const y)).ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (hp (z - y))).ne')

private theorem llr_shift_density {f g : Space n → ℝ}
    [SigmaFinite (densityMeasure f)]
    (hf : Measurable f) (hg : Measurable g)
    (hfp : ∀ z, 0 < f z) (hgp : ∀ z, 0 < g z) :
    llr (densityMeasure f) (densityMeasure g) =ᵐ[densityMeasure f]
      fun z => Real.log (f z) - Real.log (g z) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hn : ∀ᵐ z ∂(volume : Measure (Space n)), ENNReal.ofReal (g z) ≠ 0 :=
    ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (hgp z)).ne'
  filter_upwards [Measure.rnDeriv_withDensity volume hf.ennreal_ofReal,
    Measure.rnDeriv_withDensity_right (densityMeasure f) volume hg.ennreal_ofReal.aemeasurable
      hn (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)] with z hz hz'
  change Real.log (((densityMeasure f).rnDeriv
      (volume.withDensity (fun w => ENNReal.ofReal (g w)))) z).toReal = _
  rw [hz']
  unfold densityMeasure
  rw [hz, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hgp z).le, ENNReal.toReal_ofReal (hfp z).le,
    Real.log_mul (inv_ne_zero (hgp z).ne') (hfp z).ne', Real.log_inv]
  ring

/-- The nondegenerate equal-covariance Gaussian shift formula, in nats. -/
theorem klDiv_multivariateGaussian_shift {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (x y : Space n) :
    klDiv (multivariateGaussian x H) (multivariateGaussian y H) =
      ENNReal.ofReal (⟪H⁻¹.toEuclideanLin (x - y), x - y⟫ / 2) := by
  obtain ⟨g, hg, hp, hG, hlog⟩ := gaussian_density hH
  let G := multivariateGaussian (0 : Space n) H
  let P := multivariateGaussian x H
  let Q := multivariateGaussian y H
  let L : Space n →L[ℝ] Space n := toEuclideanCLM (𝕜 := ℝ) H⁻¹
  let d := x - y
  let T : Space n → Space n := fun z => x + z
  let R : Space n → Space n := fun z => z - x
  let B : Space n →L[ℝ] ℝ := innerSL ℝ (L d) + (innerSL ℝ d).comp L
  let c := ⟪L d, d⟫ / 2
  have hT : Measurable T := measurable_const.add measurable_id
  have hR : Measurable R := measurable_id.sub_const x
  have hmap : G.map T = P := map_add_multivariateGaussian_zero H x
  have hRmap : P.map R = G := by
    rw [← hmap, Measure.map_map hR hT, show R ∘ T = id by
      funext z; simp [R, T, add_sub_cancel_left], Measure.map_id]
  have hP : P = densityMeasure (fun z => g (z - x)) := by
    rw [← hmap, show G = densityMeasure g from hG, shift_densityMeasure x hg]
  have hQ : Q = densityMeasure (fun z => g (z - y)) := by
    dsimp [Q]
    rw [← map_add_multivariateGaussian_zero H y, hG, shift_densityMeasure y hg]
  have he : llr P Q =ᵐ[P] fun z => B (R z) / 2 + c := by
    let : SigmaFinite (densityMeasure (fun z => g (z - x))) := hP ▸ inferInstance
    have hh := llr_shift_density (f := fun z => g (z - x)) (g := fun z => g (z - y))
      (hg.comp (measurable_id.sub_const x))
      (hg.comp (measurable_id.sub_const y)) (fun z => hp (z - x)) (fun z => hp (z - y))
    rw [← hP, ← hQ] at hh
    filter_upwards [hh] with z hz
    rw [hz]
    have hx := hlog (z - x)
    have hy := hlog (z - y)
    change -Real.log (g (z - x)) = ⟪L (z - x), z - x⟫ / 2 + _ + _ at hx
    change -Real.log (g (z - y)) = ⟪L (z - y), z - y⟫ / 2 + _ + _ at hy
    have hd : z - y = (z - x) + d := by
      dsimp [d]
      abel
    rw [hd, map_add, inner_add_left, inner_add_right, inner_add_right, ← hd] at hy
    simp only [B, R, c, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    rw [real_inner_comm (L (z - x)) d]
    linarith
  have hI : Integrable (fun z => B z / 2 + c) G :=
    ((B.integrable_comp IsGaussian.integrable_fun_id).div_const 2).add (integrable_const c)
  have hIR : Integrable (fun z => B (R z) / 2 + c) P :=
    (hRmap.symm ▸ hI : Integrable (fun z => B z / 2 + c) (P.map R)).comp_measurable hR
  change klDiv P Q = ENNReal.ofReal c
  rw [klDiv_of_ac_of_integrable (multivariateGaussian_shift_ac hH x y)
    (hIR.congr he.symm), integral_congr_ae he]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [← integral_map hR.aemeasurable (show AEStronglyMeasurable (fun z => B z / 2 + c) (P.map R) from
      (show Measurable (fun z => B z / 2 + c) by fun_prop).aestronglyMeasurable),
    hRmap, integral_add ((B.integrable_comp IsGaussian.integrable_fun_id).div_const 2)
      (integrable_const c), integral_div, B.integral_comp_comm IsGaussian.integrable_fun_id,
    integral_id_multivariateGaussian]
  simp

theorem klDiv_multivariateGaussian_shift_quadratic {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (x y : Space n) :
    klDiv (multivariateGaussian x H) (multivariateGaussian y H) =
      ENNReal.ofReal (quadratic H⁻¹ (x - y) / 2) := by
  rw [klDiv_multivariateGaussian_shift hH, real_inner_comm]
  exact congrArg (fun r : ℝ => ENNReal.ofReal (r / 2))
    (inner_toEuclideanCLM H⁻¹ (x - y) (x - y))

theorem toReal_klDiv_multivariateGaussian_shift {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (x y : Space n) :
    (klDiv (multivariateGaussian x H) (multivariateGaussian y H)).toReal =
      quadratic H⁻¹ (x - y) / 2 := by
  rw [klDiv_multivariateGaussian_shift_quadratic hH, ENNReal.toReal_ofReal]
  apply div_nonneg _ (by norm_num)
  simpa [quadratic] using hH.inv.posSemidef.dotProduct_mulVec_nonneg
    (fun i => (x - y) i)

private theorem quadratic_scalar_covariance (v : ℝ) (x : Space n) :
    quadratic (v • 1) x = v * ‖x‖ ^ 2 := by
  rw [quadratic, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, smul_eq_mul, pow_two]

theorem klDiv_multivariateGaussian_isotropic_shift {v : ℝ} (hv : 0 < v) (x y : Space n) :
    klDiv (multivariateGaussian x (v • 1)) (multivariateGaussian y (v • 1)) =
      ENNReal.ofReal (‖x - y‖ ^ 2 / (2 * v)) := by
  have hI : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  rw [klDiv_multivariateGaussian_shift_quadratic (hI.smul hv),
    HeatClip.inv_smul_pos hI hv, inv_one, quadratic_scalar_covariance]
  congr 1
  ring

/-- A lower bound on the Gaussian noise covariance bounds the shift cost in
terms of the Euclidean displacement. -/
theorem quadratic_inv_le_norm_sq_div {H : Matrix (Fin n) (Fin n) ℝ} {v : ℝ}
    (hv : 0 < v) (hH : v • 1 ≤ H) (x : Space n) :
    quadratic H⁻¹ x ≤ ‖x‖ ^ 2 / v := by
  have hI : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  have hinv := HeatClip.inv_antitone (hI.smul hv) hH
  rw [HeatClip.inv_smul_pos hI hv, inv_one] at hinv
  have hq := (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg (fun i => x i)
  rw [Matrix.sub_mulVec, dotProduct_sub] at hq
  have h := sub_nonneg.mp hq
  change quadratic H⁻¹ x ≤ quadratic (v⁻¹ • 1) x at h
  rw [quadratic_scalar_covariance] at h
  simpa [div_eq_mul_inv, mul_comm] using h

end Networks.Heat
