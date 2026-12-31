import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open MeasureTheory Set

namespace Capacity

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The diagonal entry of the threshold projection in the eigenbasis of the covariance. -/
def thresholdDiagonal (x : ι → ℝ) (a : ℝ) (i : ι) : ℝ :=
  if a ≤ x i then 1 else 0

def covarianceTheta (x : ℝ) : ℝ := x / (1 + x)

/-- The coefficient of the first-order covariance bound, expanded in the eigenbasis.
The matrix `D` in the paper is symmetric, so the trace contains squares of its entries. -/
def covarianceCoefficient (x : ι → ℝ) (D F : ι → ι → ℝ) : ℝ :=
  (3 / 2) * (∑ i, (covarianceTheta (x i) - x i / 2)) -
    (∑ i, ∑ j, covarianceTheta (x i) * (1 - x j) * D i j ^ 2) -
    (1 / 2) * (∑ i, F i i * (1 - x i))

/-- The projection coefficient, expanded as the trace term minus the squared
Frobenius norm. Each summand of that norm uses the binary product `p i * (1 - p j)`. -/
def projectionCoefficient (p : ι → ℝ) (D F : ι → ι → ℝ) : ℝ :=
  ((∑ i, F i i * (p i - 1)) - (∑ i, ∑ j, p i * (1 - p j) * D i j ^ 2)) / 2

omit [Fintype ι] in
theorem thresholdDiagonal_binary (x : ι → ℝ) (a : ℝ) (i : ι) :
    thresholdDiagonal x a i = 0 ∨ thresholdDiagonal x a i = 1 := by
  unfold thresholdDiagonal
  split <;> simp

theorem covarianceCoefficient_binary (p : ι → ℝ) (D F : ι → ι → ℝ)
    (hp : ∀ i, p i = 0 ∨ p i = 1) :
    covarianceCoefficient p D F = projectionCoefficient p D F := by
  have htheta (i : ι) : covarianceTheta (p i) = p i / 2 := by
    rcases hp i with h | h <;> rw [h] <;> norm_num [covarianceTheta]
  simp only [covarianceCoefficient, projectionCoefficient, htheta, sub_self,
    Finset.sum_const_zero, mul_zero, zero_sub]
  have hcross (i j : ι) :
      p i / 2 * (1 - p j) * D i j ^ 2 = (p i * (1 - p j) * D i j ^ 2) / 2 := by ring
  have hlinear (i : ι) : F i i * (p i - 1) = -(F i i * (1 - p i)) := by ring
  simp only [hcross, ← Finset.sum_div, hlinear, Finset.sum_neg_distrib]
  ring

/-- The cross-block entries are `p i * D i j * (1 - p j)`. The second sum is
the squared Frobenius norm of the cross-block matrix. -/
theorem projectionCoefficient_frobenius (p : ι → ℝ) (D F : ι → ι → ℝ)
    (hp : ∀ i, p i = 0 ∨ p i = 1) :
    2 * projectionCoefficient p D F =
      (∑ i, F i i * (p i - 1)) - (∑ i, ∑ j, (p i * D i j * (1 - p j)) ^ 2) := by
  have hcross (i j : ι) :
      p i * (1 - p j) * D i j ^ 2 = (p i * D i j * (1 - p j)) ^ 2 := by
    rcases hp i with hi | hi <;> rcases hp j with hj | hj <;> simp [hi, hj]
  simp only [projectionCoefficient, hcross]
  ring

-- The interval omits the single point 0, which has measure zero.
private def thresholdMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

private instance : IsFiniteMeasure thresholdMeasure := by
  constructor
  simp [thresholdMeasure]

private theorem thresholdMeasure_real_univ : thresholdMeasure.real univ = 1 := by
  simp [thresholdMeasure, measureReal_restrict_apply, Real.volume_real_Ioc]

private theorem integrable_indicator_const_threshold {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (s.indicator fun _ ↦ (1 : ℝ)) thresholdMeasure :=
  (integrable_const 1).indicator hs

private theorem threshold_expectation_indicator {b c : ℝ} (hb : 0 ≤ b) (hc : c ≤ 1) :
    (∫ a, (Ioc b c).indicator (fun _ ↦ (1 : ℝ)) a ∂thresholdMeasure) = max (c - b) 0 := by
  change (∫ a, (Ioc b c).indicator (1 : ℝ → ℝ) a ∂thresholdMeasure) = _
  rw [integral_indicator_one measurableSet_Ioc]
  unfold thresholdMeasure
  rw [measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hb hc), Real.volume_real_Ioc]

omit [Fintype ι] in
private theorem threshold_pointwise (x : ι → ℝ) (i : ι) :
    (fun a ↦ thresholdDiagonal x a i) =ᵐ[thresholdMeasure]
      (Ioc 0 (x i)).indicator (fun _ ↦ (1 : ℝ)) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 1)
    measurableSet_Ioc] with a ha
  by_cases hai : a ≤ x i <;> simp [thresholdDiagonal, Set.indicator, hai, ha.1]

omit [Fintype ι] in
private theorem threshold_cross_pointwise (x : ι → ℝ) (i j : ι) :
    (fun a ↦ thresholdDiagonal x a i * (1 - thresholdDiagonal x a j)) =
      (Ioc (x j) (x i)).indicator (fun _ ↦ (1 : ℝ)) := by
  funext a
  by_cases hai : a ≤ x i <;> by_cases haj : a ≤ x j <;>
    simp [thresholdDiagonal, Set.indicator, hai, haj, not_lt.mpr, lt_of_not_ge]

omit [Fintype ι] in
private theorem threshold_integrable (x : ι → ℝ) (i : ι) :
    Integrable (fun a ↦ thresholdDiagonal x a i) thresholdMeasure :=
  (integrable_indicator_const_threshold measurableSet_Ioc).congr
    (threshold_pointwise x i).symm

omit [Fintype ι] in
private theorem threshold_cross_integrable (x : ι → ℝ) (i j : ι) :
    Integrable (fun a ↦ thresholdDiagonal x a i * (1 - thresholdDiagonal x a j))
      thresholdMeasure := by
  rw [threshold_cross_pointwise]
  exact integrable_indicator_const_threshold measurableSet_Ioc

omit [Fintype ι] in
private theorem threshold_expectation (x : ι → ℝ) (i : ι)
    (h0 : 0 ≤ x i) (h1 : x i ≤ 1) :
    (∫ a, thresholdDiagonal x a i ∂thresholdMeasure) = x i := by
  rw [integral_congr_ae (threshold_pointwise x i),
    threshold_expectation_indicator le_rfl h1, sub_zero, max_eq_left h0]

omit [Fintype ι] in
private theorem threshold_cross_expectation (x : ι → ℝ) (i j : ι)
    (h0 : 0 ≤ x j) (h1 : x i ≤ 1) :
    (∫ a, thresholdDiagonal x a i * (1 - thresholdDiagonal x a j) ∂thresholdMeasure) =
      max (x i - x j) 0 := by
  rw [threshold_cross_pointwise, threshold_expectation_indicator h0 h1]

private theorem projection_integrable (x : ι → ℝ) (D F : ι → ι → ℝ) :
    Integrable (fun a ↦ projectionCoefficient (thresholdDiagonal x a) D F) thresholdMeasure := by
  unfold projectionCoefficient
  apply Integrable.div_const
  apply Integrable.sub
  · apply integrable_finsetSum
    intro i _
    exact ((threshold_integrable x i).sub (integrable_const 1)).const_mul _
  · apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (threshold_cross_integrable x i j).mul_const _

private theorem projection_expectation (x : ι → ℝ) (D F : ι → ι → ℝ)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    (∫ a, projectionCoefficient (thresholdDiagonal x a) D F ∂thresholdMeasure) =
      projectionCoefficient x D F +
      ((∑ i, ∑ j, x i * (1 - x j) * D i j ^ 2) -
        (∑ i, ∑ j, max (x i - x j) 0 * D i j ^ 2)) / 2 := by
  have hi (i : ι) :
      Integrable (fun a ↦ F i i * (thresholdDiagonal x a i - 1)) thresholdMeasure :=
    ((threshold_integrable x i).sub (integrable_const 1)).const_mul _
  have hij (i j : ι) :
      Integrable (fun a ↦ thresholdDiagonal x a i * (1 - thresholdDiagonal x a j) * D i j ^ 2)
        thresholdMeasure := (threshold_cross_integrable x i j).mul_const _
  have hlinear (i : ι) :
      (∫ a, F i i * (thresholdDiagonal x a i - 1) ∂thresholdMeasure) =
        F i i * (x i - 1) := by
    rw [integral_const_mul, integral_sub (threshold_integrable x i) (integrable_const 1),
      integral_const, thresholdMeasure_real_univ, one_smul,
      threshold_expectation x i (hx i).1 (hx i).2]
  have hcross (i j : ι) :
      (∫ a, thresholdDiagonal x a i * (1 - thresholdDiagonal x a j) * D i j ^ 2
        ∂thresholdMeasure) = max (x i - x j) 0 * D i j ^ 2 := by
    rw [integral_mul_const, threshold_cross_expectation x i j (hx j).1 (hx i).2]
  have hrow (i : ι) :
      (∫ a, ∑ j, thresholdDiagonal x a i * (1 - thresholdDiagonal x a j) * D i j ^ 2
        ∂thresholdMeasure) = ∑ j, max (x i - x j) 0 * D i j ^ 2 := by
    rw [integral_finsetSum _ (fun j _ ↦ hij i j)]
    simp_rw [hcross]
  unfold projectionCoefficient
  rw [integral_div,
    integral_sub (integrable_finsetSum _ (fun i _ ↦ hi i))
      (integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hij i j))),
    integral_finsetSum _ (fun i _ ↦ hi i),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hij i j))]
  simp_rw [hlinear, hrow]
  ring

private theorem theta_identity {x : ℝ} (h : 0 ≤ x) :
    covarianceTheta x - x / 2 = covarianceTheta x * (1 - x) / 2 := by
  unfold covarianceTheta
  have hden : 1 + x ≠ 0 := by linarith
  field_simp
  ring

private theorem covariance_le_expected_projection (x : ι → ℝ) (D F : ι → ι → ℝ)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hD : ∀ i, 1 ≤ D i i) :
    covarianceCoefficient x D F ≤
      ∫ a, projectionCoefficient (thresholdDiagonal x a) D F ∂thresholdMeasure := by
  rw [projection_expectation x D F hx]
  have hlinear (i : ι) : F i i * (x i - 1) = -(F i i * (1 - x i)) := by ring
  -- The diagonal terms absorb the positive theta correction.
  classical
  have hbound (i j : ι) :
      max (x i - x j) 0 / 2 * D i j ^ 2 +
          (if i = j then (3 / 4) * covarianceTheta (x i) * (1 - x i) else 0) ≤
        covarianceTheta (x i) * (1 - x j) * D i j ^ 2 := by
    have hi0 := (hx i).1
    have hi1 := (hx i).2
    have hj0 := (hx j).1
    have hj1 := (hx j).2
    have ht : x i / 2 ≤ covarianceTheta (x i) := by
      unfold covarianceTheta
      apply (le_div_iff₀ (by linarith)).2
      nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hi1)]
    by_cases h : i = j
    · subst j
      simp only [sub_self, max_self, zero_div, zero_mul, ite_true, zero_add]
      have htheta : 0 ≤ covarianceTheta (x i) := (div_nonneg hi0 (by linarith))
      have hd : (3 / 4 : ℝ) ≤ D i i ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hD i)) (show 0 ≤ D i i + 1 by linarith [hD i])]
      calc
        (3 / 4) * covarianceTheta (x i) * (1 - x i) =
            covarianceTheta (x i) * (1 - x i) * (3 / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (mul_nonneg htheta (sub_nonneg.mpr hi1))
    · rw [ite_eq_right h, add_zero]
      have hpos : max (x i - x j) 0 ≤ x i * (1 - x j) :=
        max_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hi1) hj0])
          (mul_nonneg hi0 (sub_nonneg.mpr hj1))
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        max (x i - x j) 0 / 2 ≤ x i * (1 - x j) / 2 := by linarith
        _ = (x i / 2) * (1 - x j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hj1)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ ↦
    Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun j _ ↦ hbound i j))
  have hdiag (i : ι) :
      (∑ j, if i = j then (3 / 4) * covarianceTheta (x i) * (1 - x i) else 0) =
        (3 / 4) * covarianceTheta (x i) * (1 - x i) :=
    Finset.sum_ite_eq_of_mem Finset.univ i
      (fun _ : ι ↦ (3 / 4) * covarianceTheta (x i) * (1 - x i)) (Finset.mem_univ i)
  have hmul (i j : ι) :
      max (x i - x j) 0 / 2 * D i j ^ 2 = (max (x i - x j) 0 * D i j ^ 2) / 2 := by
    ring
  simp only [Finset.sum_add_distrib, hdiag, hmul, ← Finset.sum_div] at hsum
  unfold covarianceCoefficient projectionCoefficient
  simp only [hlinear, Finset.sum_neg_distrib]
  simp_rw [theta_identity (hx _).1]
  simp only [← Finset.sum_div]
  have hquarter :
      (∑ i, (3 / 4) * covarianceTheta (x i) * (1 - x i)) =
        (3 / 4) * ∑ i, covarianceTheta (x i) * (1 - x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [hquarter] at hsum
  linarith only [hsum]

/-- A common spectral threshold gives a projection whose coefficient is at least
the coefficient of the original covariance. -/
theorem exists_threshold_projection (x : ι → ℝ) (D F : ι → ι → ℝ)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hD : ∀ i, 1 ≤ D i i) :
    ∃ a ∈ Ioc (0 : ℝ) 1, covarianceCoefficient x D F ≤
      projectionCoefficient (thresholdDiagonal x a) D F := by
  by_contra! h
  let difference (a : ℝ) := covarianceCoefficient x D F -
    projectionCoefficient (thresholdDiagonal x a) D F
  have hi : Integrable difference thresholdMeasure :=
    (integrable_const _).sub (projection_integrable x D F)
  have hp : ∀ᵐ a ∂thresholdMeasure, 0 < difference a := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 1)
      measurableSet_Ioc] with a ha
    exact sub_pos.mpr (h a ha)
  have hn : 0 < ∫ a, difference a ∂thresholdMeasure := by
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ ha ↦ ha.le) hi).2
    have hs : Function.support difference ∈ ae thresholdMeasure :=
      hp.mono (fun _ ha ↦ ne_of_gt ha)
    have heq : Function.support difference =ᵐ[thresholdMeasure] univ :=
      Filter.eventuallyEqSet_univ.mpr hs
    rw [measure_congr heq]
    simp [thresholdMeasure, Measure.restrict_apply, Real.volume_Ioc]
  change 0 < ∫ a, (covarianceCoefficient x D F -
    projectionCoefficient (thresholdDiagonal x a) D F) ∂thresholdMeasure at hn
  rw [integral_sub (integrable_const _) (projection_integrable x D F),
    integral_const, thresholdMeasure_real_univ, one_smul] at hn
  exact (not_lt_of_ge (covariance_le_expected_projection x D F hx hD)) (sub_pos.mp hn)

end
end Capacity
