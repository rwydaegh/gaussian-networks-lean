import Networks.HeatFaintScore
import Networks.HeatDensityMoments

/-! Square integrability of the posterior means at a weak Gaussian observation. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory
open scoped BigOperators

namespace Networks.Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The norm of the conditional mean is bounded by the sum of the norms of the
possible input values. This bound is uniform over the observation. -/
theorem norm_mixturePosteriorMean_le_sum {p : Ω → ℝ} (X A : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (x : Space n) :
    ‖mixturePosteriorMean p X H A x‖ ≤ ∑ ω, ‖A ω‖ := by
  let w : Ω → ℝ := fun ω => p ω * gaussianDensity H (x - X ω)
  let C := ∑ ω, ‖A ω‖
  have hw (ω : Ω) : 0 ≤ w ω := mul_nonneg (hp ω) (gaussianDensity_pos hH _).le
  have hC (ω : Ω) : ‖A ω‖ ≤ C :=
    Finset.single_le_sum (fun z _ => norm_nonneg (A z)) (Finset.mem_univ ω)
  have hnorm : ‖∑ ω, w ω • A ω‖ ≤ mixtureDensity p X H x * C := by
    calc
      _ ≤ ∑ ω, ‖w ω • A ω‖ := norm_sum_le _ _
      _ ≤ ∑ ω, w ω * C := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw ω)]
        exact mul_le_mul_of_nonneg_left (hC ω) (hw ω)
      _ = _ := by rw [← Finset.sum_mul]; rfl
  have hpos := mixtureDensity_pos X hH hp hp1 x
  rw [mixturePosteriorMean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpos.le)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])

/-- A Gaussian channel with positive definite noise has continuous finite posterior means. -/
theorem continuous_mixturePosteriorMean {p : Ω → ℝ} (X A : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    Continuous (mixturePosteriorMean p X H A) := by
  have hG : Continuous (gaussianDensity H) := (contDiff_gaussianDensity H 0).continuous
  have hM : Continuous (mixtureDensity p X H) := (contDiff_mixtureDensity p X H 0).continuous
  have hI : Continuous (fun x => (mixtureDensity p X H x)⁻¹) :=
    hM.inv₀ (fun x => (mixtureDensity_pos X hH hp hp1 x).ne')
  unfold mixturePosteriorMean
  exact hI.smul (continuous_finsetSum _ fun ω _ => by fun_prop)

/-- Square integrability against the actual mixture density follows from any
pointwise estimate of affine growth. -/
theorem mixtureDensity_integrable_sq_norm_of_affine_growth {p : Ω → ℝ} (X : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (g : Space n → Space n) (hg : Continuous g) {C K : ℝ}
    (hbound : ∀ x, ‖g x‖ ≤ C + K * ‖x‖) :
    Integrable (fun x => mixtureDensity p X H x * ‖g x‖ ^ 2) := by
  let f := mixtureDensity p X H
  have hdom : Integrable (fun x => (2 * C ^ 2) * f x + (2 * K ^ 2) * (f x * ‖x‖ ^ 2)) :=
    ((mixtureDensity_integrable p X hH).const_mul _).add
      ((mixtureDensity_integrable_norm_pow p X hH 2).const_mul _)
  have hf : Continuous f := (contDiff_mixtureDensity p X H 0).continuous
  refine hdom.mono' ((hf.mul (hg.norm.pow 2)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have hfx : 0 ≤ f x := (mixtureDensity_pos X hH hp hp1 x).le
  have hsquare : ‖g x‖ ^ 2 ≤ 2 * C ^ 2 + 2 * K ^ 2 * ‖x‖ ^ 2 := by
    have hb := pow_le_pow_left₀ (norm_nonneg (g x)) (hbound x) 2
    nlinarith only [hb, sq_nonneg (C - K * ‖x‖)]
  change ‖f x * ‖g x‖ ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hfx (sq_nonneg _))]
  calc
    _ ≤ f x * (2 * C ^ 2 + 2 * K ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hsquare hfx
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- The difference between the finite posterior mean and any affine reference
mean has an integrable squared norm under the mixture density. -/
theorem mixtureDensity_integrable_sq_norm_posterior_sub_affine {p : Ω → ℝ}
    (X A : Ω → Space n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (L : Space n →L[ℝ] Space n) (a : Space n) :
    Integrable (fun x => mixtureDensity p X H x *
      ‖mixturePosteriorMean p X H A x - (L x + a)‖ ^ 2) := by
  refine mixtureDensity_integrable_sq_norm_of_affine_growth X hH hp hp1
    (fun x => mixturePosteriorMean p X H A x - (L x + a))
    ((continuous_mixturePosteriorMean X A hH hp hp1).sub (L.continuous.add continuous_const))
    (C := (∑ ω, ‖A ω‖) + ‖a‖) (K := ‖L‖) ?_
  intro x
  calc
    _ ≤ ‖mixturePosteriorMean p X H A x‖ + ‖L x + a‖ := norm_sub_le _ _
    _ ≤ (∑ ω, ‖A ω‖) + (‖L‖ * ‖x‖ + ‖a‖) := add_le_add
      (norm_mixturePosteriorMean_le_sum X A hH hp hp1 x)
      ((norm_add_le _ _).trans (add_le_add (L.le_opNorm x) le_rfl))
    _ = _ := by ring

/-- The posterior error in the relative score is square integrable. -/
theorem mixtureDensity_integrable_sq_norm_weak_error {p : Ω → ℝ} (B : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Integrable (fun x => mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 x *
      ‖mixturePosteriorMean p (fun ω => Real.sqrt s • B ω) 1 B x - gaussianBPosterior S s x‖ ^ 2) := by
  let L : Space n →L[ℝ] Space n := Real.sqrt s •
    S.toEuclideanLin.toContinuousLinearMap.comp (1 + s • S)⁻¹.toEuclideanLin.toContinuousLinearMap
  have hL (x : Space n) : L x + (0 : Space n) = gaussianBPosterior S s x := by
    rw [add_zero]
    rfl
  simpa only [hL] using mixtureDensity_integrable_sq_norm_posterior_sub_affine
    (fun ω => Real.sqrt s • B ω) B Matrix.PosDef.one hp hp1 L 0

end Networks.Heat
