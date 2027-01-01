import Networks.HeatDensity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Likelihood scores of the weak observation and its Gaussian reference. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Networks.Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The Bayes posterior mean of a function of the input label after observing
`X` plus independent Gaussian noise with covariance `H`. -/
def mixturePosteriorMean (p : Ω → ℝ) (X : Ω → Space n)
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Ω → Space n) (y : Space n) : Space n :=
  (mixtureDensity p X H y)⁻¹ • ∑ ω, (p ω * gaussianDensity H (y - X ω)) • A ω

private theorem quadratic_eq_inner (H : Matrix (Fin n) (Fin n) ℝ) (x : Space n) :
    quadratic H x = ⟪x, H.toEuclideanLin x⟫ := by
  simp [quadratic, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]

private theorem hasFDerivAt_quadratic {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (x : Space n) :
    HasFDerivAt (quadratic H) (2 • innerSL ℝ (H.toEuclideanLin x)) x := by
  let L : Space n →L[ℝ] Space n := H.toEuclideanLin.toContinuousLinearMap
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hd : HasFDerivAt L L x := L.hasFDerivAt
  rw [show quadratic H = fun y => ⟪y, L y⟫ from funext (quadratic_eq_inner H)]
  have hi := (hasFDerivAt_id x).inner ℝ hd
  change HasFDerivAt (fun y => ⟪y, L y⟫) _ x at hi
  convert hi using 1
  apply ContinuousLinearMap.ext
  intro y
  simp only [smul_apply, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.id_apply, id_eq]
  change 2 • ⟪H.toEuclideanLin x, y⟫ = ⟪x, H.toEuclideanLin y⟫ + ⟪y, H.toEuclideanLin x⟫
  rw [two_nsmul, ← hsymm x y, real_inner_comm y]

private theorem hasFDerivAt_exponent {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (x : Space n) :
    HasFDerivAt (fun y => -(quadratic H⁻¹ y) / 2) (innerSL ℝ (-H⁻¹.toEuclideanLin x)) x := by
  have hd := (hasFDerivAt_quadratic hH.inv x).const_mul (- (1 / 2 : ℝ))
  convert hd using 1
  · ext y
    ring
  · ext y
    simp [innerSL_apply_apply]

/-- The score of a positive definite centered Gaussian has gradient `-H⁻¹ x`. -/
theorem hasFDerivAt_log_gaussianDensity {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (x : Space n) :
    HasFDerivAt (fun y => Real.log (gaussianDensity H y))
      (innerSL ℝ (-H⁻¹.toEuclideanLin x)) x := by
  have hd := (hasFDerivAt_exponent hH.isHermitian x).const_add (Real.log (gaussianNormalizer H))
  convert hd using 1
  ext y
  rw [gaussianDensity, Real.log_mul (gaussianNormalizer_pos hH).ne' (Real.exp_pos _).ne',
    Real.log_exp]

private theorem hasFDerivAt_gaussianDensity {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (x : Space n) :
    HasFDerivAt (gaussianDensity H)
      (gaussianDensity H x • innerSL ℝ (-H⁻¹.toEuclideanLin x)) x := by
  change HasFDerivAt (fun y => gaussianNormalizer H * Real.exp (-(quadratic H⁻¹ y) / 2)) _ x
  simpa only [gaussianDensity, smul_smul] using
    (hasFDerivAt_exponent hH x).exp.const_mul (gaussianNormalizer H)

/-- The score of any normalized finite mixture with positive definite common
noise has gradient `H⁻¹ (E[X|Y=x] - x)`. -/
theorem hasFDerivAt_log_mixtureDensity {p : Ω → ℝ} (X : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (x : Space n) :
    HasFDerivAt (fun y => Real.log (mixtureDensity p X H y))
      (innerSL ℝ (H⁻¹.toEuclideanLin (mixturePosteriorMean p X H X x - x))) x := by
  let F : Ω → Space n →L[ℝ] ℝ := fun ω =>
    (p ω * gaussianDensity H (x - X ω)) • innerSL ℝ (H⁻¹.toEuclideanLin (X ω - x))
  have hd (ω : Ω) : HasFDerivAt (fun y => p ω * gaussianDensity H (y - X ω)) (F ω) x := by
    have hc := (hasFDerivAt_gaussianDensity hH.isHermitian (x - X ω)).comp x
      ((hasFDerivAt_id x).sub_const (X ω))
    simpa [F, Function.comp_def, smul_smul, ← map_neg, neg_sub] using hc.const_mul (p ω)
  have hsum : HasFDerivAt (mixtureDensity p X H) (∑ ω, F ω) x :=
    HasFDerivAt.fun_sum fun ω _ => hd ω
  have hx := (mixtureDensity_pos X hH hp hp1 x).ne'
  have hsplit : (∑ ω, (p ω * gaussianDensity H (x - X ω)) • (X ω - x)) =
      (∑ ω, (p ω * gaussianDensity H (x - X ω)) • X ω) - mixtureDensity p X H x • x := by
    simp only [mixtureDensity, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  have hmean : (mixtureDensity p X H x)⁻¹ •
      (∑ ω, (p ω * gaussianDensity H (x - X ω)) • (X ω - x)) =
        mixturePosteriorMean p X H X x - x := by
    rw [hsplit, smul_sub, mixturePosteriorMean, smul_smul, inv_mul_cancel₀ hx, one_smul]
  have hF : (∑ ω, F ω) =
      innerSL ℝ (H⁻¹.toEuclideanLin (∑ ω, (p ω * gaussianDensity H (x - X ω)) • (X ω - x))) := by
    simp only [map_sum, map_smul, F]
  simpa only [hF, ← map_smul, hmean] using hsum.log hx

private theorem mixturePosteriorMean_smul (p : Ω → ℝ) (X A : Ω → Space n)
    (H : Matrix (Fin n) (Fin n) ℝ) (x : Space n) (r : ℝ) :
    mixturePosteriorMean p X H (fun ω => r • A ω) x = r • mixturePosteriorMean p X H A x := by
  simp only [mixturePosteriorMean, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [smul_smul]
  congr 1
  ring

/-- For `X = √s B + G₁`, the score has gradient `√s E[B|X=x] - x`. -/
theorem hasFDerivAt_log_mixtureDensity_unit {p : Ω → ℝ} (B : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (s : ℝ) (x : Space n) :
    HasFDerivAt (fun y => Real.log (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 y))
      (innerSL ℝ (Real.sqrt s •
        mixturePosteriorMean p (fun ω => Real.sqrt s • B ω) 1 B x - x)) x := by
  simpa [Matrix.toLpLin_one, mixturePosteriorMean_smul] using
    hasFDerivAt_log_mixtureDensity (fun ω => Real.sqrt s • B ω) Matrix.PosDef.one hp hp1 x

/-- The Gaussian regression mean of the input at the weak observation. -/
def gaussianBPosterior (S : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (x : Space n) : Space n :=
  Real.sqrt s • S.toEuclideanLin ((1 + s • S)⁻¹.toEuclideanLin x)

private theorem gaussianBPosterior_score (S : Matrix (Fin n) (Fin n) ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hH : (1 + s • S).PosDef) (x : Space n) :
    Real.sqrt s • gaussianBPosterior S s x - x = -(1 + s • S)⁻¹.toEuclideanLin x := by
  have h := Matrix.mul_nonsing_inv (1 + s • S) (isUnit_iff_ne_zero.mpr hH.det_pos.ne')
  have happly := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.toEuclideanLin x) h
  simp only [toLpLin_mul_same, LinearMap.comp_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, toLpLin_one, LinearMap.id_apply] at happly
  let u := (1 + s • S)⁻¹.toEuclideanLin x
  change u + s • S.toEuclideanLin u = x at happly
  rw [gaussianBPosterior, smul_smul, Real.mul_self_sqrt hs, sub_eq_iff_eq_add]
  change s • S.toEuclideanLin u = -u + x
  calc
    _ = -u + (u + s • S.toEuclideanLin u) := by abel
    _ = _ := congrArg (fun y => -u + y) happly

/-- The shared-noise auxiliary observation has this conditional mean in the
Gaussian reference. Its matrix regression coefficient is `√s (3I + S) (I + sS)⁻¹`. -/
theorem gaussianAuxiliaryMean_eq (S : Matrix (Fin n) (Fin n) ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hH : (1 + s • S).PosDef) (x : Space n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((Real.sqrt s • ((3 : ℝ) • 1 + S)) * (1 + s • S)⁻¹) x =
      (1 - 3 * s) • gaussianBPosterior S s x + (3 * Real.sqrt s) • x := by
  let u := (1 + s • S)⁻¹.toEuclideanLin x
  have hu : x - Real.sqrt s • gaussianBPosterior S s x = u := by
    have h := congrArg Neg.neg (gaussianBPosterior_score S hs hH x)
    simpa only [neg_sub, neg_neg, u] using h
  change (((Real.sqrt s • ((3 : ℝ) • 1 + S)) * (1 + s • S)⁻¹).toEuclideanLin) x = _
  simp only [toLpLin_mul_same, LinearMap.comp_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, toLpLin_one, LinearMap.id_apply]
  change Real.sqrt s • ((3 : ℝ) • u + S.toEuclideanLin u) = _
  rw [smul_add, smul_smul, mul_comm (Real.sqrt s) 3]
  change (3 * Real.sqrt s) • u + gaussianBPosterior S s x = _
  rw [← hu, smul_sub, smul_smul, mul_assoc, Real.mul_self_sqrt hs, sub_smul, one_smul]
  abel

/-- The relative score is `√s` times the difference of the two posterior means. -/
theorem hasFDerivAt_log_likelihood_weak {p : Ω → ℝ} (B : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hH : (1 + s • S).PosDef) (x : Space n) :
    HasFDerivAt (fun y => Real.log (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 y /
      gaussianDensity (1 + s • S) y))
      (innerSL ℝ (Real.sqrt s • (mixturePosteriorMean p (fun ω => Real.sqrt s • B ω) 1 B x -
        gaussianBPosterior S s x))) x := by
  have hd := (hasFDerivAt_log_mixtureDensity_unit B hp hp1 s x).sub
    (hasFDerivAt_log_gaussianDensity hH x)
  rw [← gaussianBPosterior_score S hs hH x, ← map_sub] at hd
  convert hd using 1
  · ext y
    rw [Real.log_div (mixtureDensity_pos _ Matrix.PosDef.one hp hp1 y).ne'
      (gaussianDensity_pos hH y).ne']
    rfl
  · rw [smul_sub]
    congr 1
    abel

/-- The squared norm of the relative score carries exactly the observation power `s`. -/
theorem sq_norm_fderiv_log_likelihood_weak {p : Ω → ℝ} (B : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hH : (1 + s • S).PosDef) (x : Space n) :
    ‖fderiv ℝ (fun y => Real.log (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 y /
      gaussianDensity (1 + s • S) y)) x‖ ^ 2 =
      s * ‖mixturePosteriorMean p (fun ω => Real.sqrt s • B ω) 1 B x -
        gaussianBPosterior S s x‖ ^ 2 := by
  rw [(hasFDerivAt_log_likelihood_weak B hp hp1 S hs hH x).fderiv,
    innerSL_apply_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s),
    mul_pow, Real.sq_sqrt hs]

/-- Relative Fisher information of the weak observation is the posterior mean
error integrated under its actual density, times the observation power. -/
theorem integral_sq_norm_fderiv_log_likelihood_weak {p : Ω → ℝ} (B : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hH : (1 + s • S).PosDef) :
    (∫ x, mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 x *
      ‖fderiv ℝ (fun y => Real.log (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 y /
        gaussianDensity (1 + s • S) y)) x‖ ^ 2) =
      s * ∫ x, mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 x *
        ‖mixturePosteriorMean p (fun ω => Real.sqrt s • B ω) 1 B x -
          gaussianBPosterior S s x‖ ^ 2 := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [sq_norm_fderiv_log_likelihood_weak B hp hp1 S hs hH x]
    ring

end Networks.Heat
