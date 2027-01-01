import Networks.HeatDensityEnvelope
import Networks.HeatDensityMoments

/-! Entropy and Gaussian reference comparison for finite Gaussian mixtures. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace Networks.Heat

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {n : ℕ}
variable {p : Ω → ℝ} {q : Γ → ℝ} {H R : Matrix (Fin n) (Fin n) ℝ}

private theorem integrable_mixtureDensity_weighted_log
    (X : Ω → Space n) (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) {g : Space n → ℝ} (hg : Measurable g)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ y, |Real.log (g y)| ≤ C * (1 + ‖y‖ ^ 2)) :
    Integrable (fun y => mixtureDensity p X H y * Real.log (g y)) := by
  obtain ⟨C, hC, hbound⟩ := hbound
  have hm := (contDiff_mixtureDensity p X H 0).continuous.measurable
  have hi : Integrable (fun y => C * (mixtureDensity p X H y +
      mixtureDensity p X H y * ‖y‖ ^ 2)) :=
    ((mixtureDensity_integrable p X hH).add
      (mixtureDensity_integrable_norm_pow p X hH 2)).const_mul C
  refine hi.mono' (hm.mul (Real.measurable_log.comp hg)).aestronglyMeasurable ?_
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mixtureDensity_pos X hH hp hp1 y)]
  calc
    _ ≤ mixtureDensity p X H y * (C * (1 + ‖y‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hbound y) (mixtureDensity_pos X hH hp hp1 y).le
    _ = _ := by ring

/-- The cross entropy of two positive finite mixtures is finite. -/
theorem integrable_mixtureDensity_log_mixtureDensity
    (X : Ω → Space n) (Y : Γ → Space n) (hH : H.PosDef) (hR : R.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hq : ∀ γ, 0 ≤ q γ) (hq1 : ∑ γ, q γ = 1) :
    Integrable (fun y => mixtureDensity p X H y * Real.log (mixtureDensity q Y R y)) :=
  integrable_mixtureDensity_weighted_log X hH hp hp1
    (contDiff_mixtureDensity q Y R 0).continuous.measurable
    (exists_abs_log_mixtureDensity_le Y hR hq hq1)

theorem integrable_mixtureDensity_log_gaussianDensity
    (X : Ω → Space n) (m : Space n) (hH : H.PosDef) (hR : R.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    Integrable (fun y => mixtureDensity p X H y * Real.log (gaussianDensity R (y - m))) :=
  integrable_mixtureDensity_weighted_log X hH hp hp1
    ((contDiff_gaussianDensity R 0).continuous.measurable.comp (measurable_id.sub_const m))
    (exists_abs_log_gaussianDensity_le hR m)

theorem integrable_densityKL {f g : Space n → ℝ}
    (hf : ∀ y, 0 < f y) (hg : ∀ y, 0 < g y)
    (hself : Integrable (fun y => f y * Real.log (f y)))
    (hcross : Integrable (fun y => f y * Real.log (g y))) :
    Integrable (fun y => f y * Real.log (f y / g y)) := by
  simp_rw [Real.log_div (hf _).ne' (hg _).ne', mul_sub]
  exact hself.sub hcross

/-- The relative entropy of two normalized positive densities is nonnegative. -/
theorem densityKL_nonneg {f g : Space n → ℝ}
    (hf : ∀ y, 0 < f y) (hg : ∀ y, 0 < g y) (hfi : Integrable f) (hgi : Integrable g)
    (hf1 : ∫ y, f y = 1) (hg1 : ∫ y, g y = 1)
    (hKL : Integrable (fun y => f y * Real.log (f y / g y))) :
    0 ≤ densityKL f g := by
  have hpoint (y : Space n) : f y - g y ≤ f y * Real.log (f y / g y) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hg y) (hf y))
    have hm := mul_le_mul_of_nonneg_left hlog (hf y).le
    simp only [Real.log_div (hg y).ne' (hf y).ne', mul_sub, mul_one] at hm
    rw [show f y * (g y / f y) = g y by field_simp [(hf y).ne']] at hm
    rw [Real.log_div (hf y).ne' (hg y).ne', mul_sub]
    linarith
  have h := integral_mono (hfi.sub hgi) hKL hpoint
  change (∫ y, f y - g y) ≤ _ at h
  rw [integral_sub hfi hgi, hf1, hg1, sub_self] at h
  exact h

theorem integrable_mixtureDensity_gaussian_log_ratio
    (X : Ω → Space n) (m : Space n) (hH : H.PosDef) (hR : R.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    Integrable (fun y => mixtureDensity p X H y *
      Real.log (mixtureDensity p X H y / gaussianDensity R (y - m))) :=
  integrable_densityKL (mixtureDensity_pos X hH hp hp1) (fun _ => gaussianDensity_pos hR _)
    (integrable_mixtureDensity_log_mixtureDensity X X hH hH hp hp1 hp hp1)
    (integrable_mixtureDensity_log_gaussianDensity X m hH hR hp hp1)

theorem mixtureDensity_gaussian_KL_nonneg
    (X : Ω → Space n) (m : Space n) (hH : H.PosDef) (hR : R.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    0 ≤ densityKL (mixtureDensity p X H) (fun y => gaussianDensity R (y - m)) :=
  densityKL_nonneg (mixtureDensity_pos X hH hp hp1) (fun _ => gaussianDensity_pos hR _)
    (mixtureDensity_integrable p X hH) (gaussianDensity_integrable hR m)
    (mixtureDensity_integral X hH hp hp1) (gaussianDensity_integral hR m)
    (integrable_mixtureDensity_gaussian_log_ratio X m hH hR hp hp1)

private theorem mul_quadratic_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (y : Space n) (d : ℝ) :
    d * quadratic A y = ∑ i, ∑ j, A i j * (d * (y j * y i)) := by
  unfold quadratic mulVec
  simp only [dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mixtureDensity_integrable_quadratic
    (p : Ω → ℝ) (X : Ω → Space n) (hH : H.PosDef) (A : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun y => mixtureDensity p X H y * quadratic A y) := by
  simp_rw [mul_quadratic_eq_sum]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ =>
      (mixtureDensity_integrable_coord_mul p X hH j i).const_mul (A i j)

theorem mixtureDensity_integral_quadratic
    (X : Ω → Space n) (hH : H.PosDef)
    (hp1 : ∑ ω, p ω = 1) (hX : mean p X = 0) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ y, mixtureDensity p X H y * quadratic A y) =
      Matrix.trace (A * (covariance p X + H)) := by
  simp_rw [mul_quadratic_eq_sum]
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ =>
      (mixtureDensity_integrable_coord_mul p X hH j i).const_mul (A i j))]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ =>
    (mixtureDensity_integrable_coord_mul p X hH j i).const_mul (A i j))]
  simp only [integral_const_mul, mixtureDensity_second_moment X hH hp1 hX,
    Matrix.mul_apply, Matrix.add_apply]

/-- Comparison with an arbitrary centered Gaussian reference, in doubled entropy units. -/
theorem heat_reference (X : Ω → Space n) (hH : H.PosDef) (hR : R.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hX : mean p X = 0) :
    h0 (mixtureDensity p X H) =
      Real.log R.det + Matrix.trace (R⁻¹ * (covariance p X + H - R)) -
        2 * densityKL (mixtureDensity p X H) (gaussianDensity R) := by
  let f := mixtureDensity p X H
  let c := (n : ℝ) * Real.log (2 * Real.pi) + Real.log R.det
  have hself : Integrable (fun y => f y * Real.log (f y)) :=
    integrable_mixtureDensity_log_mixtureDensity X X hH hH hp hp1 hp hp1
  have hcross : Integrable (fun y => f y * Real.log (gaussianDensity R y)) := by
    simpa using integrable_mixtureDensity_log_gaussianDensity X 0 hH hR hp hp1
  have hcrossval :
      (∫ y, f y * Real.log (gaussianDensity R y)) =
        -(c + Matrix.trace (R⁻¹ * (covariance p X + H))) / 2 := by
    have he (y : Space n) : f y * Real.log (gaussianDensity R y) =
        -(c * f y + f y * quadratic R⁻¹ y) / 2 := by
      rw [log_gaussianDensity hR]
      dsimp [c]
      ring
    simp_rw [he]
    rw [integral_div, integral_neg,
      integral_add ((mixtureDensity_integrable p X hH).const_mul c)
        (mixtureDensity_integrable_quadratic p X hH R⁻¹),
      integral_const_mul, mixtureDensity_integral X hH hp hp1, mul_one,
      mixtureDensity_integral_quadratic X hH hp1 hX]
  change 2 * (∫ y, f y * -Real.log (f y)) - _ = _ - 2 * densityKL f (gaussianDensity R)
  rw [densityKL]
  have hf (y : Space n) : 0 < f y := mixtureDensity_pos X hH hp hp1 y
  simp_rw [Real.log_div (hf _).ne' (gaussianDensity_pos hR _).ne', mul_sub, mul_neg]
  rw [integral_neg, integral_sub hself hcross, hcrossval,
    Matrix.trace_sub, Matrix.nonsing_inv_mul _ hR.det_pos.ne'.isUnit,
    Matrix.trace_one, Fintype.card_fin,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  dsimp [c]
  ring

end Networks.Heat
