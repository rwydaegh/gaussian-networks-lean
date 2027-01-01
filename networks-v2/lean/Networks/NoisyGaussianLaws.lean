import Networks.NoisyGaussianInformation
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Independent Gaussian additions in the cut test channel. -/

noncomputable section

namespace Networks.NoisyGaussian

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter
open Letters.Channel (Space)
open Letters.ScoreTest (info)
open Capacity.NoiseComparison (densityMeasure differentialEntropy gaussian_density)
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {m n : ℕ}

private theorem conjugate_cov_psd (B : Matrix (Fin n) (Fin m) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef) : (B * K * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hK.mul_mul_conjTranspose_same B

private theorem euclidean_inner_mul (A : Matrix (Fin n) (Fin n) ℝ) (x y : Space n) :
    ⟪x, A.toEuclideanLin y⟫ = x ⬝ᵥ A *ᵥ y := inner_toEuclideanCLM A x y

/-- The covariance of a linear image of a centered Gaussian, also for
    rectangular maps and singular input covariance. -/
theorem gaussian_linear_map (B : Matrix (Fin n) (Fin m) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef) :
    (multivariateGaussian 0 K).map B.toEuclideanLin = multivariateGaussian 0 (B * K * Bᵀ) := by
  apply Measure.ext_of_charFun
  funext t
  have hm := B.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have h := B.toEuclideanLin_conjTranspose_eq_adjoint
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have hm' : charFun ((multivariateGaussian 0 K).map B.toEuclideanLin) t =
      charFun (multivariateGaussian 0 K) (Bᵀ.toEuclideanLin t) := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop), h]
    simp only [LinearMap.adjoint_inner_right]
  rw [hm', charFun_multivariateGaussian hK,
    charFun_multivariateGaussian (conjugate_cov_psd B hK)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 2
  rw [← euclidean_inner_mul, ← euclidean_inner_mul, h,
    toLpLin_mul 2 2 2 (B * K) Bᵀ, toLpLin_mul 2 2 2 B K,
    LinearMap.comp_apply, LinearMap.comp_apply, h, LinearMap.adjoint_inner_left]

/-- Independent centered Gaussians add their covariances. -/
theorem gaussian_add (B : Matrix (Fin n) (Fin m) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (hD : D.PosSemidef) :
    ((multivariateGaussian 0 K).prod (multivariateGaussian 0 D)).map
      (fun p => B.toEuclideanLin p.1 + p.2) = multivariateGaussian 0 (D + B * K * Bᵀ) := by
  let P := multivariateGaussian 0 K
  let Q := multivariateGaussian 0 D
  have hm := B.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have he : (P.prod Q).map (fun p => B.toEuclideanLin p.1 + p.2) =
      ((P.map B.toEuclideanLin).prod Q).map (fun p => p.1 + p.2) := by
    have h := Measure.map_prod_map P Q hm (measurable_id (α := Space n))
    rw [Measure.map_id] at h
    rw [h, Measure.map_map (by fun_prop) (hm.prodMap measurable_id)]
    rfl
  have hS := conjugate_cov_psd B hK
  change (P.prod Q).map _ = _
  rw [he, show P.map B.toEuclideanLin = multivariateGaussian 0 (B * K * Bᵀ)
    from gaussian_linear_map B hK]
  apply Measure.ext_of_charFun
  rw [charFun_map_add_prod_eq_mul]
  funext t
  rw [Pi.mul_apply, charFun_multivariateGaussian hS, charFun_multivariateGaussian hD,
    charFun_multivariateGaussian (hD.add hS), ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, add_mulVec,
    dotProduct_add, Complex.ofReal_add]
  ring_nf

/-- The scalar coordinates of the additive observation have their actual
    Gaussian marginal laws. -/
theorem gaussian_add_coord_law (B : Matrix (Fin n) (Fin m) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (hD : D.PosSemidef) (i : Fin n) :
    HasLaw (fun p : Space m × Space n => (B.toEuclideanLin p.1 + p.2) i)
      (gaussianReal 0 ((D + B * K * Bᵀ) i i).toNNReal)
      ((multivariateGaussian 0 K).prod (multivariateGaussian 0 D)) := by
  have hB := B.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hf : Measurable (fun p : Space m × Space n => B.toEuclideanLin p.1 + p.2) :=
    (hB.comp measurable_fst).add measurable_snd
  have h := (measurePreserving_eval_multivariateGaussian (μ := (0 : Space n))
    (hD.add (conjugate_cov_psd B hK)) (i := i)).comp
      (show MeasurePreserving _ _ _ from ⟨hf, gaussian_add B hK hD⟩)
  exact h.hasLaw

theorem gaussian_log_integrable {J : Matrix (Fin n) (Fin n) ℝ}
    {g : Space n → ℝ} (hlog : ∀ x, -Real.log (g x) =
      ⟪J⁻¹.toEuclideanLin x, x⟫ / 2 +
        (n : ℝ) / 2 * Real.log (2 * Real.pi) + Real.log J.det / 2) :
    Integrable (fun x => Real.log (g x)) (multivariateGaussian 0 J) := by
  let μ := multivariateGaussian (0 : Space n) J
  let A := toEuclideanCLM (𝕜 := ℝ) J⁻¹
  have hm : Integrable (fun x : Space n => ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  have hq : Integrable (fun x : Space n => ⟪A x, x⟫) μ := by
    refine (hm.const_mul ‖A‖).mono' (A.continuous.inner continuous_id).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    calc
      |⟪A x, x⟫| ≤ ‖A x‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖x‖ ^ 2 := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _)
  have h := (((hq.div_const 2).add
    (integrable_const ((n : ℝ) / 2 * Real.log (2 * Real.pi)))).add
      (integrable_const (Real.log J.det / 2))).neg
  refine h.congr (ae_of_all _ fun x => ?_)
  change -((⟪J⁻¹.toEuclideanLin x, x⟫ / 2 + (n : ℝ) / 2 * Real.log (2 * Real.pi)) +
    Real.log J.det / 2) = Real.log (g x)
  rw [← hlog, neg_neg]

/-- Finite mutual information in a linear Gaussian channel. The output
    and conditional output entropies are taken under their actual laws. -/
theorem gaussian_add_info (B : Matrix (Fin n) (Fin m) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (hD : D.PosDef) :
    let I := info ((multivariateGaussian 0 K).prod (multivariateGaussian 0 D)) Prod.fst
      (fun p => B.toEuclideanLin p.1 + p.2)
    I ≠ ∞ ∧ I.toReal / Real.log 2 = entropyGainBits (D + B * K * Bᵀ) D := by
  let P := multivariateGaussian (0 : Space m) K
  let A := D + B * K * Bᵀ
  have hA : A.PosDef := hD.add_posSemidef (conjugate_cov_psd B hK)
  obtain ⟨f, hf, hfp, hDlaw, hfl⟩ := gaussian_density hD
  obtain ⟨g, hg, hgp, hAlaw, hgl⟩ := gaussian_density hA
  have : IsProbabilityMeasure (densityMeasure f) := hDlaw ▸ inferInstance
  have hY := gaussian_add B hK hD.posSemidef
  rw [hDlaw, show D + B * K * Bᵀ = A from rfl, hAlaw] at hY
  have hfi := gaussian_log_integrable hfl
  have hgi := gaussian_log_integrable hgl
  rw [hDlaw] at hfi
  rw [hAlaw] at hgi
  have hi := info_additive P B.toEuclideanLin.continuous_of_finiteDimensional.measurable
    hf hg hfp hgp hY hfi hgi
  intro I
  have hI : I = info (P.prod (densityMeasure f)) Prod.fst
      (fun p => B.toEuclideanLin p.1 + p.2) := by dsimp [I, P]; rw [hDlaw]
  rw [hI]
  exact ⟨hi.1, by rw [hi.2, entropyGainBits, hAlaw, hDlaw]⟩

end Networks.NoisyGaussian
