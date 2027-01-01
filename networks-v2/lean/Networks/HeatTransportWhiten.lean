import Networks.HeatTransportMean
import Networks.HeatTransportEntropy
import Networks.HeatFlowBounds
import Networks.HeatDensityMoments
import Mathlib.Analysis.Matrix.Order

/-! Whitening the Gaussian reference used in the logarithmic Sobolev bound. -/

noncomputable section

namespace Networks.HeatTransport

open Letters.Channel Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {n : ℕ}

/-- The linear map that sends the reference covariance to the identity. -/
def whitener (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (CFC.sqrt K)⁻¹

private theorem sqrt_cov_isUnit {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    IsUnit (CFC.sqrt K) := by
  have hd : (CFC.sqrt K).det * (CFC.sqrt K).det = K.det := by
    rw [← det_mul, CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  refine isUnit_iff_ne_zero.mpr fun hzero ↦ hK.det_pos.ne' ?_
  rw [← hd, hzero, zero_mul]

private theorem sqrt_cov_transpose (K : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt K)ᵀ = CFC.sqrt K := by
  have hs : IsSelfAdjoint (CFC.sqrt K) := (CFC.sqrt_nonneg K).isSelfAdjoint
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hs.star_eq

theorem whitener_det_ne_zero {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    (whitener K).det ≠ 0 := by
  have hu : IsUnit (whitener K) := isUnit_nonsing_inv_iff.mpr (sqrt_cov_isUnit hK)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)

theorem whitener_transpose (K : Matrix (Fin n) (Fin n) ℝ) :
    (whitener K)ᵀ = whitener K := by
  rw [whitener, transpose_nonsing_inv, sqrt_cov_transpose]

theorem whitener_inv_transpose_eq {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    (whitener K)⁻¹ᵀ = CFC.sqrt K := by
  let := (sqrt_cov_isUnit hK).invertible
  rw [whitener, inv_inv_of_invertible, sqrt_cov_transpose]

/-- Congruence by the whitener gives the standard Gaussian covariance. -/
theorem whitener_conjugate {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    whitener K * K * (whitener K)ᵀ = 1 := by
  have hS := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_cov_isUnit hK)
  calc
    _ = (CFC.sqrt K)⁻¹ * (CFC.sqrt K * CFC.sqrt K) * (CFC.sqrt K)⁻¹ := by
      rw [whitener_transpose, whitener, CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg]
    _ = _ := by
      rw [← Matrix.mul_assoc (CFC.sqrt K)⁻¹, Matrix.nonsing_inv_mul _ hS, one_mul,
        Matrix.mul_nonsing_inv _ hS]

/-- The inverse transpose of the whitener takes a relative score into the
whitened coordinates. Its squared Euclidean norm grows by at most `‖K‖`. -/
theorem whitener_inv_transpose_norm_sq_le {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    (v : Space n) :
    ‖((whitener K)⁻¹ᵀ).toEuclideanLin v‖ ^ 2 ≤ ‖K‖ * ‖v‖ ^ 2 := by
  let S := CFC.sqrt K
  have hs : Sᴴ = S := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact sqrt_cov_transpose K
  have hnorm : ‖S‖ ^ 2 = ‖K‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hs]
    exact congrArg norm (CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg)
  rw [whitener_inv_transpose_eq hK]
  change ‖toEuclideanCLM (𝕜 := ℝ) S v‖ ^ 2 ≤ _
  calc
    _ ≤ (‖S‖ * ‖v‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [← l2_opNorm_toEuclideanCLM]
      exact (toEuclideanCLM (𝕜 := ℝ) S).le_opNorm v
    _ = _ := by rw [mul_pow, hnorm]

section RelativeScore

open Heat HeatFlow
open WithLp

variable {Ω : Type*} [Fintype Ω]

/-- The negative relative score in Euclidean coordinates. -/
def relativeScore (p : Ω → ℝ) (X : Ω → Space n) (H K : Cov n) (y : Space n) : Space n :=
  toLp 2 (score p X H y - componentScore K y)

theorem relativeScore_norm_sq (p : Ω → ℝ) (X : Ω → Space n) (H K : Cov n) (y : Space n) :
    ‖relativeScore p X H K y‖ ^ 2 = ∑ i, (score p X H y i - componentScore K y i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The Fisher information of a mixture relative to a centered Gaussian. -/
def relativeScoreEnergy (p : Ω → ℝ) (X : Ω → Space n) (H K : Cov n) : ℝ :=
  ∫ y, mixtureDensity p X H y * ‖relativeScore p X H K y‖ ^ 2

private theorem measurable_relativeScore {p : Ω → ℝ} (X : Ω → Space n) {H K : Cov n} :
    Measurable (relativeScore p X H K) := by
  unfold relativeScore
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro i
  have hg (a : Ω) : Measurable (fun y => gaussianDensity H (y - X a)) :=
    ((contDiff_gaussianDensity H 0).continuous.comp
      (continuous_id.sub continuous_const)).measurable
  have hm : Measurable (mixtureDensity p X H) := (contDiff_mixtureDensity p X H 0).continuous.measurable
  have hc (L : Cov n) : Measurable (fun y : Space n => componentScore L y i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp
      L⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hg' (a : Ω) : Measurable (fun y : Space n => p a * gaussianDensity H (y - X a) *
      componentScore H (y - X a) i) :=
    (measurable_const.mul (hg a)).mul ((hc H).comp (measurable_id.sub_const _))
  simp only [Pi.sub_apply, score, pdfGrad, neg_neg]
  exact ((Finset.measurable_sum _ fun a _ => hg' a).div hm).sub (hc K)

/-- Gaussian-tail moments make the squared relative score integrable. -/
theorem relativeScoreEnergy_integrable {p : Ω → ℝ} (X : Ω → Space n)
    {H K : Cov n} (hH : H.PosDef) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    Integrable (fun y => mixtureDensity p X H y * ‖relativeScore p X H K y‖ ^ 2) := by
  obtain ⟨C, hC, hscore⟩ := exists_abs_score_le X hH hp hp1
  let R := ‖K⁻¹‖
  let D := C + R
  have href (y : Space n) (i : Fin n) : |componentScore K y i| ≤ R * ‖y‖ := by
    change |(K⁻¹.toEuclideanLin y) i| ≤ _
    calc
      _ ≤ ‖K⁻¹.toEuclideanLin y‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (K⁻¹.toEuclideanLin y) i
      _ ≤ _ := by
        change ‖toEuclideanCLM (𝕜 := ℝ) K⁻¹ y‖ ≤ _
        rw [show R = ‖toEuclideanCLM (𝕜 := ℝ) K⁻¹‖ from (l2_opNorm_toEuclideanCLM _).symm]
        exact (toEuclideanCLM (𝕜 := ℝ) K⁻¹).le_opNorm y
  have hbound (y : Space n) : ‖relativeScore p X H K y‖ ^ 2 ≤
      (n : ℝ) * (2 * D^2 * (1 + ‖y‖^2)) := by
    rw [relativeScore_norm_sq]
    conv_rhs => rw [show (n : ℝ) = (Finset.univ : Finset (Fin n)).card by simp, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    have hb := (abs_sub _ _).trans (add_le_add (hscore y i) (href y i))
    have hb' : |score p X H y i - componentScore K y i| ≤ D * (1 + ‖y‖) := by
      refine hb.trans ?_
      dsimp [D]
      nlinarith only [show 0 ≤ R from norm_nonneg _]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hb' 2
    rw [sq_abs, mul_pow] at hs
    have hsum : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by
      nlinarith only [sq_nonneg (‖y‖ - 1)]
    exact hs.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg D)).trans_eq (by ring))
  have h0 := mixtureDensity_integrable p X hH
  have h2 := mixtureDensity_integrable_norm_pow p X hH 2
  have he := (h0.add h2).const_mul ((n : ℝ) * (2 * D ^ 2))
  refine he.mono' (((contDiff_mixtureDensity p X H 0).continuous.measurable.mul
    ((measurable_relativeScore X (p := p) (H := H) (K := K)).norm.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mixtureDensity_pos X hH hp hp1 y).le (sq_nonneg _))]
  have hb := mul_le_mul_of_nonneg_left (hbound y) (mixtureDensity_pos X hH hp hp1 y).le
  exact hb.trans_eq (by simp only [Pi.add_apply]; ring)

/-- Changing coordinates applies the inverse transpose to the relative score. -/
theorem relativeScore_pushCov {p : Ω → ℝ} (X : Ω → Space n) {A H K : Cov n}
    (hA : A.det ≠ 0) (hH : H.PosDef) (y : Space n) :
    relativeScore p (fun a => A.toEuclideanLin (X a)) (pushCov A H) (pushCov A K)
      (A.toEuclideanLin y) = (A⁻¹ᵀ).toEuclideanLin (relativeScore p X H K y) := by
  unfold relativeScore
  rw [score_pushCov X hA hH, componentScore_pushCov hA]
  exact congrArg (toLp 2) (mulVec_sub A⁻¹ᵀ (score p X H y) (componentScore K y)).symm

/-- The relative score energy in coordinates that whiten `K` is bounded by
`‖K‖` times the original relative score energy. -/
theorem relativeScoreEnergy_whitener_le {p : Ω → ℝ} (X : Ω → Space n) {H K : Cov n}
    (hH : H.PosDef) (hK : K.PosDef) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    relativeScoreEnergy p (fun a => (whitener K).toEuclideanLin (X a))
      (pushCov (whitener K) H) 1 ≤ ‖K‖ * relativeScoreEnergy p X H K := by
  let A := whitener K
  let X' := fun a => A.toEuclideanLin (X a)
  let Φ (y : Space n) := mixtureDensity p X' (pushCov A H) y *
    ‖relativeScore p X' (pushCov A H) (pushCov A K) y‖ ^ 2
  let Ψ (y : Space n) := mixtureDensity p X H y *
    ‖(A⁻¹ᵀ).toEuclideanLin (relativeScore p X H K y)‖ ^ 2
  have hA : A.det ≠ 0 := whitener_det_ne_zero hK
  have hI : pushCov A K = 1 := whitener_conjugate hK
  have he (y : Space n) : Φ (A.toEuclideanLin y) = |A.det|⁻¹ * Ψ y := by
    unfold Φ Ψ X'
    rw [relativeScore_pushCov X hA hH, mixtureDensity_pushCov p X hA hH]
    ring
  have hcomp := integral_comp_toEuclideanLin hA Φ
  simp_rw [he, integral_const_mul] at hcomp
  have hint : (∫ y, Φ y) = ∫ y, Ψ y := by
    exact mul_left_cancel₀ (by positivity : |A.det|⁻¹ ≠ 0) hcomp.symm
  have hmono (y : Space n) : Ψ y ≤ ‖K‖ * (mixtureDensity p X H y * ‖relativeScore p X H K y‖ ^ 2) := by
    dsimp [Ψ]
    rw [← mul_assoc, mul_comm ‖K‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (whitener_inv_transpose_norm_sq_le hK _)
      (mixtureDensity_pos X hH hp hp1 y).le
  have hrhs := (relativeScoreEnergy_integrable (K := K) X hH hp hp1).const_mul ‖K‖
  have hΨ : Integrable Ψ := by
    refine hrhs.mono' ?_ ?_
    · exact ((contDiff_mixtureDensity p X H 0).continuous.measurable.mul
        (((A⁻¹ᵀ).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
          (measurable_relativeScore X)).norm.pow_const 2)).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact hmono y
      · exact mul_nonneg (mixtureDensity_pos X hH hp hp1 y).le (sq_nonneg _)
  change relativeScoreEnergy p X' (pushCov A H) 1 ≤ _
  rw [← hI]
  change (∫ y, Φ y) ≤ _
  rw [hint, relativeScoreEnergy, ← integral_const_mul]
  exact integral_mono hΨ hrhs hmono

/-- A logarithmic Sobolev bound for standard Gaussian references gives the
matrix-covariance bound by whitening the original observations. -/
theorem gaussianLogSobolev_of_std {p : Ω → ℝ} (X : Ω → Space n) {H K : Cov n}
    (hH : H.PosDef) (hK : K.PosDef) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hstd : ∀ (Z : Ω → Space n) (N : Cov n), N.PosDef →
      densityKL (mixtureDensity p Z N) (gaussianDensity 1) ≤ relativeScoreEnergy p Z N 1 / 2) :
    densityKL (mixtureDensity p X H) (gaussianDensity K) ≤
      ‖K‖ / 2 * relativeScoreEnergy p X H K := by
  let A := whitener K
  let Z := fun a => A.toEuclideanLin (X a)
  let N := pushCov A H
  have hA : A.det ≠ 0 := whitener_det_ne_zero hK
  have hI : pushCov A K = 1 := whitener_conjugate hK
  have hN : N.PosDef := pushCov_posDef hA hH
  have hKL : densityKL (mixtureDensity p Z N) (gaussianDensity (pushCov A K)) =
      densityKL (mixtureDensity p X H) (gaussianDensity K) := densityKL_pushCov p X hA hK hH
  rw [hI] at hKL
  rw [← hKL]
  calc
    _ ≤ relativeScoreEnergy p Z N 1 / 2 := hstd Z N hN
    _ ≤ _ := by
      have he := relativeScoreEnergy_whitener_le X hH hK hp hp1
      change relativeScoreEnergy p Z N 1 ≤ ‖K‖ * relativeScoreEnergy p X H K at he
      linarith only [he]

end RelativeScore

end Networks.HeatTransport
