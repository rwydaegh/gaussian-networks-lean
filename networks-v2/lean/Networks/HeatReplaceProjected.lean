import Capacity.NoiseComparison
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Projected second moments under the couplings used for the high spectral directions. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory
open scoped RealInnerProductSpace

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [NormedAddCommGroup E]
variable {μ : Measure Ω} {ν : Measure Ξ}

/-- The expected squared norm under the stated coupling law. -/
def secondMoment (μ : Measure Ω) (X : Ω → E) : ℝ := ∫ ω, ‖X ω‖ ^ 2 ∂μ

private theorem integrable_sq_norm {X : Ω → E} (hX : MemLp X 2 μ) :
    Integrable (fun ω => ‖X ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX

variable [InnerProductSpace ℝ E]

private theorem integrable_inner {L Z : Ω → E} (hL : MemLp L 2 μ) (hZ : MemLp Z 2 μ) :
    Integrable (fun ω => ⟪L ω, Z ω⟫) μ :=
  (hL.norm.integrable_mul hZ.norm).mono'
    (hL.aestronglyMeasurable.inner hZ.aestronglyMeasurable)
    (ae_of_all _ fun ω => abs_real_inner_le_norm (L ω) (Z ω))

/-- A self-adjoint idempotent does not increase norms. -/
theorem projection_norm_le (Q : E →L[ℝ] E)
    (hself : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫)
    (hsq : ∀ x, Q (Q x) = Q x) (x : E) :
    ‖Q x‖ ≤ ‖x‖ := by
  have h : ‖Q x‖ ^ 2 ≤ ‖x‖ * ‖Q x‖ := calc
    _ = ⟪Q x, Q x⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪x, Q x⟫ := by rw [hself, hsq]
    _ ≤ _ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  by_cases hx : Q x = 0
  · simp [hx]
  · apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
    simpa only [pow_two] using h

/-- A projected second moment is controlled by the full coupling cost and the
projected second moment of the reference. -/
theorem projected_secondMoment_le (Q : Ω → E →L[ℝ] E) (U G : Ω → E)
    (hQ : ∀ᵐ ω ∂μ, ∀ x, ‖Q ω x‖ ≤ ‖x‖)
    (hU : MemLp (fun ω => Q ω (U ω)) 2 μ)
    (hD : MemLp (fun ω => U ω - G ω) 2 μ)
    (hG : MemLp (fun ω => Q ω (G ω)) 2 μ) :
    secondMoment μ (fun ω => Q ω (U ω)) ≤
      2 * secondMoment μ (fun ω => U ω - G ω) +
        2 * secondMoment μ (fun ω => Q ω (G ω)) := by
  have hD' := (integrable_sq_norm hD).const_mul 2
  have hG' := (integrable_sq_norm hG).const_mul 2
  unfold secondMoment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hD' hG']
  apply integral_mono_ae (integrable_sq_norm hU) (hD'.add hG')
  filter_upwards [hQ] with ω hω
  have hn : ‖Q ω (U ω)‖ ≤ ‖U ω - G ω‖ + ‖Q ω (G ω)‖ := calc
    _ = ‖Q ω (U ω - G ω) + Q ω (G ω)‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖Q ω (U ω - G ω)‖ + ‖Q ω (G ω)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hω (U ω - G ω)) (le_refl _)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  change ‖Q ω (U ω)‖ ^ 2 ≤ 2 * ‖U ω - G ω‖ ^ 2 + 2 * ‖Q ω (G ω)‖ ^ 2
  nlinarith only [hs, sq_nonneg (‖U ω - G ω‖ - ‖Q ω (G ω)‖)]

/-- The mixed term vanishes when the projected noise is centered conditionally
on the signal and the projection. The hypothesis records its integral. -/
theorem secondMoment_sqrt_smul_add_of_inner_zero {v : ℝ} (hv : 0 ≤ v)
    {L Z : Ω → E} (hL : MemLp L 2 μ) (hZ : MemLp Z 2 μ)
    (hcross : (∫ ω, ⟪L ω, Z ω⟫ ∂μ) = 0) :
    secondMoment μ (fun ω => Real.sqrt v • L ω + Z ω) =
      v * secondMoment μ L + secondMoment μ Z := by
  have hIcross := integrable_inner hL hZ
  have hIL : Integrable (fun ω => v * ‖L ω‖ ^ 2) μ :=
    (integrable_sq_norm hL).const_mul v
  have hIZ := integrable_sq_norm hZ
  have hIC : Integrable (fun ω => (2 * Real.sqrt v) * ⟪L ω, Z ω⟫) μ :=
    hIcross.const_mul _
  have hpoint (ω : Ω) : ‖Real.sqrt v • L ω + Z ω‖ ^ 2 =
      v * ‖L ω‖ ^ 2 + ‖Z ω‖ ^ 2 + (2 * Real.sqrt v) * ⟪L ω, Z ω⟫ := by
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hv, real_inner_smul_left]
    ring
  have hsum := integral_add (hIL.add hIZ) hIC
  have hsum' := integral_add hIL hIZ
  simp only [Pi.add_apply] at hsum hsum'
  unfold secondMoment
  rw [integral_congr_ae (ae_of_all _ hpoint), hsum, hsum', integral_const_mul,
    integral_const_mul, hcross, mul_zero, add_zero]

/-- On a product law the mean-zero noise makes the projected mixed term vanish.
The function giving its projected second moment is allowed to depend on the
first factor, as the rank does for an isotropic Gaussian. -/
theorem projected_secondMoment_fresh_add [SFinite μ] [SFinite ν] [CompleteSpace E]
    (Q : Ω → E →L[ℝ] E) (L : Ω → E) (Z : Ξ → E) (rank : Ω → ℝ)
    (hL : MemLp (fun p : Ω × Ξ => Q p.1 (L p.1)) 2 (μ.prod ν))
    (hZ : MemLp (fun p : Ω × Ξ => Q p.1 (Z p.2)) 2 (μ.prod ν))
    (hZint : Integrable Z ν) (hZmean : (∫ ξ, Z ξ ∂ν) = 0)
    (hRank : ∀ᵐ ω ∂μ, secondMoment ν (fun ξ => Q ω (Z ξ)) = rank ω)
    {v : ℝ} (hv : 0 ≤ v) :
    secondMoment (μ.prod ν) (fun p => Q p.1 (Real.sqrt v • L p.1 + Z p.2)) =
      v * secondMoment (μ.prod ν) (fun p => Q p.1 (L p.1)) + ∫ ω, rank ω ∂μ := by
  have hcross : (∫ p : Ω × Ξ, ⟪Q p.1 (L p.1), Q p.1 (Z p.2)⟫ ∂μ.prod ν) = 0 := by
    rw [integral_prod _ (integrable_inner hL hZ)]
    apply integral_eq_zero_of_ae
    filter_upwards [] with ω
    let M := (innerSL ℝ (Q ω (L ω))).comp (Q ω)
    change (∫ ξ, M (Z ξ) ∂ν) = 0
    rw [M.integral_comp_comm hZint, hZmean, map_zero]
  have hnoise : secondMoment (μ.prod ν) (fun p => Q p.1 (Z p.2)) = ∫ ω, rank ω ∂μ := by
    unfold secondMoment
    rw [integral_prod _ (integrable_sq_norm hZ)]
    exact integral_congr_ae hRank
  simp only [map_add, map_smul]
  rw [secondMoment_sqrt_smul_add_of_inner_zero hv hL hZ hcross, hnoise]

/-- Recover the projected signal energy from a noisy coupling. The smoothed law
and the final replacement law can live on different spaces. It suffices that
the projected signal moment is the same in both. -/
theorem scaled_projected_signal_le (Q : Ξ → E →L[ℝ] E) (U G : Ξ → E)
    (hQ : ∀ᵐ ω ∂ν, ∀ x, ‖Q ω x‖ ≤ ‖x‖)
    (hU : MemLp (fun ω => Q ω (U ω)) 2 ν)
    (hD : MemLp (fun ω => U ω - G ω) 2 ν)
    (hG : MemLp (fun ω => Q ω (G ω)) 2 ν)
    {v t rank cost signal : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hsmoothing : secondMoment ν (fun ω => Q ω (U ω)) = v * signal + rank)
    (hcost : secondMoment ν (fun ω => U ω - G ω) ≤ cost)
    (href : secondMoment ν (fun ω => Q ω (G ω)) ≤ 2 * rank) :
    t * signal ≤ (t / v) * (2 * cost + 3 * rank) := by
  have h := projected_secondMoment_le Q U G hQ hU hD hG
  have hsignal : v * signal ≤ 2 * cost + 3 * rank := by
    linarith only [h, hsmoothing, hcost, href]
  calc
    _ = (t / v) * (v * signal) := by field_simp [hv.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hsignal (div_nonneg ht hv.le)

/-- Combine the three projected terms that make up the final displacement. -/
theorem projected_displacement_le (Q : Ω → E →L[ℝ] E) (L Z G : Ω → E)
    {t : ℝ} (ht : 0 ≤ t)
    (hL : MemLp (fun ω => Q ω (L ω)) 2 μ)
    (hZ : MemLp (fun ω => Q ω (Z ω)) 2 μ)
    (hG : MemLp (fun ω => Q ω (G ω)) 2 μ) :
    secondMoment μ (fun ω => Q ω (Real.sqrt t • L ω + Z ω - G ω)) ≤
      3 * (t * secondMoment μ (fun ω => Q ω (L ω)) +
        secondMoment μ (fun ω => Q ω (Z ω)) + secondMoment μ (fun ω => Q ω (G ω))) := by
  have hD : MemLp (fun ω => Q ω (Real.sqrt t • L ω + Z ω - G ω)) 2 μ := by
    simpa only [map_add, map_sub, map_smul, Pi.add_def, Pi.sub_def, Pi.smul_def] using
      ((hL.const_smul (Real.sqrt t)).add hZ).sub hG
  have hIL := (integrable_sq_norm hL).const_mul t
  have hIZ := integrable_sq_norm hZ
  have hIG := integrable_sq_norm hG
  have heq :
      (∫ ω, 3 * (t * ‖Q ω (L ω)‖ ^ 2 + ‖Q ω (Z ω)‖ ^ 2 + ‖Q ω (G ω)‖ ^ 2) ∂μ) =
        3 * (t * secondMoment μ (fun ω => Q ω (L ω)) +
          secondMoment μ (fun ω => Q ω (Z ω)) + secondMoment μ (fun ω => Q ω (G ω))) := by
    have hsum := integral_add (hIL.add hIZ) hIG
    have hsum' := integral_add hIL hIZ
    simp only [Pi.add_apply] at hsum hsum'
    unfold secondMoment
    rw [integral_const_mul, hsum, hsum', integral_const_mul]
  rw [← heq, secondMoment]
  apply integral_mono (integrable_sq_norm hD) (((hIL.add hIZ).add hIG).const_mul 3)
  intro ω
  let x := ‖Real.sqrt t • Q ω (L ω)‖
  let y := ‖Q ω (Z ω)‖
  let z := ‖Q ω (G ω)‖
  have hx : x ^ 2 = t * ‖Q ω (L ω)‖ ^ 2 := by
    dsimp only [x]
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
  have hn : ‖Q ω (Real.sqrt t • L ω + Z ω - G ω)‖ ≤ x + y + z := by
    simp only [map_sub, map_add, map_smul, x, y, z]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  change ‖Q ω (Real.sqrt t • L ω + Z ω - G ω)‖ ^ 2 ≤ 3 * (t * ‖Q ω (L ω)‖ ^ 2 + y ^ 2 + z ^ 2)
  nlinarith only [hs, hx, sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

/-- The high-direction displacement bound after the noisy coupling. The two
couplings share the projected signal energy and the expected rank. -/
theorem projected_displacement_le_from_smoothed
    (Q : Ω → E →L[ℝ] E) (R : Ξ → E →L[ℝ] E)
    (L Z G : Ω → E) (U V : Ξ → E)
    (hR : ∀ᵐ ω ∂ν, ∀ x, ‖R ω x‖ ≤ ‖x‖)
    (hL : MemLp (fun ω => Q ω (L ω)) 2 μ)
    (hZ : MemLp (fun ω => Q ω (Z ω)) 2 μ)
    (hG : MemLp (fun ω => Q ω (G ω)) 2 μ)
    (hU : MemLp (fun ω => R ω (U ω)) 2 ν)
    (hD : MemLp (fun ω => U ω - V ω) 2 ν)
    (hV : MemLp (fun ω => R ω (V ω)) 2 ν)
    {a v t rank cost : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hsmoothing : secondMoment ν (fun ω => R ω (U ω)) =
      v * secondMoment μ (fun ω => Q ω (L ω)) + rank)
    (hcost : secondMoment ν (fun ω => U ω - V ω) ≤ cost)
    (href : secondMoment ν (fun ω => R ω (V ω)) ≤ 2 * rank)
    (hsmallNoise : secondMoment μ (fun ω => Q ω (Z ω)) ≤ 2 * a * rank)
    (hsmallRef : secondMoment μ (fun ω => Q ω (G ω)) ≤ 2 * a * rank) :
    secondMoment μ (fun ω => Q ω (Real.sqrt t • L ω + Z ω - G ω)) ≤
      6 * (t / v) * cost + (9 * (t / v) + 12 * a) * rank := by
  have hsignal := scaled_projected_signal_le R U V hR hU hD hV hv ht hsmoothing hcost href
  have hfinal := projected_displacement_le Q L Z G ht hL hZ hG
  linarith only [hfinal, hsignal, hsmallNoise, hsmallRef]

section Gaussian

open Letters.Channel Matrix ProbabilityTheory

variable {n : ℕ}

/-- The energy of a linear image of a centered Gaussian is a covariance trace. -/
theorem gaussian_linear_secondMoment (A : Matrix (Fin n) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    secondMoment (multivariateGaussian (0 : Space n) C) A.toEuclideanLin =
      ((Aᴴ * A) * C).trace := by
  have hnorm (x : Space n) : ‖A.toEuclideanLin x‖ ^ 2 = ⟪(Aᴴ * A).toEuclideanLin x, x⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
      ← LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul 2 2 2]
  have hcov : Capacity.NoiseComparison.covarianceMatrix (multivariateGaussian (0 : Space n) C) = C := by
    ext i j
    rw [Capacity.NoiseComparison.covarianceMatrix, covarianceBilin_multivariateGaussian hC]
    simp [dotProduct, mulVec, EuclideanSpace.single]
  unfold secondMoment
  simp_rw [hnorm]
  rw [Capacity.NoiseComparison.quadratic_moment
    (integrable_sq_norm IsGaussian.memLp_two_id)
    (integral_id_multivariateGaussian (μ := (0 : Space n)) (S := C)), hcov]

/-- A white Gaussian contributes the trace of the orthogonal projection. -/
theorem stdGaussian_projection_secondMoment (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsHermitian) (hP₂ : P * P = P) :
    secondMoment (stdGaussian (Space n)) P.toEuclideanLin = P.trace := by
  rw [← multivariateGaussian_zero_one, gaussian_linear_secondMoment P PosSemidef.one,
    hP.eq, hP₂, mul_one]

/-- A covariance bounded by `k I` contributes at most `k` times the
squared Frobenius norm. For an orthogonal projection this is `k` times its trace. -/
theorem gaussian_linear_secondMoment_le (A : Matrix (Fin n) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {k : ℝ} (hk : (k • 1 - C).PosSemidef) :
    secondMoment (multivariateGaussian (0 : Space n) C) A.toEuclideanLin ≤
      k * (Aᴴ * A).trace := by
  rw [gaussian_linear_secondMoment A hC]
  have htrace := (hk.conjTranspose_mul_mul_same Aᴴ).trace_nonneg
  rw [conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, trace_sub,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul, smul_eq_mul] at htrace
  rw [trace_mul_comm A Aᴴ, trace_mul_cycle] at htrace
  exact sub_nonneg.mp htrace

end Gaussian

end Networks.HeatReplace
