import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Capacity

/-- A positive rational perturbation scale below the analytic radius, with the
order-fifteen error bounded by one eighth of the order-fourteen gap. -/
theorem exists_scale (l : ℕ) (ξ Δ : ℚ) (C δ : ℝ)
    (hl : 0 < l) (hξ : 0 < ξ) (hΔ : 0 < Δ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ s : ℚ, 0 < s ∧ (s : ℝ) < δ ∧ (s : ℝ) ≤ 1 ∧
      ((ξ : ℝ)^2 / 4 * C + C) * (s : ℝ)^15 ≤
        (((ξ^2 * s^14 / (4 * (l : ℚ)) : ℚ) : ℝ) * (Δ : ℝ) / 8) := by
  let error : ℝ := (ξ : ℝ)^2 / 4 * C + C
  let gap : ℝ := (ξ : ℝ)^2 / (4 * (l : ℝ)) * (Δ : ℝ) / 8
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hξ' : 0 < (ξ : ℝ) := by exact_mod_cast hξ
  have hΔ' : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  have herror : 0 ≤ error := by
    dsimp [error]
    positivity
  have hgap : 0 < gap := by
    dsimp [gap]
    positivity
  have hdenom : 0 < error + 1 := add_pos_of_nonneg_of_pos herror zero_lt_one
  have hbound : 0 < min δ (min 1 (gap / (error + 1))) :=
    lt_min hδ (lt_min zero_lt_one (div_pos hgap hdenom))
  obtain ⟨s, hs, hslt⟩ := exists_rat_btwn hbound
  have hsδ : (s : ℝ) < δ := lt_of_lt_of_le hslt (min_le_left _ _)
  have hsmin : (s : ℝ) < min 1 (gap / (error + 1)) :=
    lt_of_lt_of_le hslt (min_le_right _ _)
  refine ⟨s, by exact_mod_cast hs, hsδ, (hsmin.trans_le (min_le_left _ _)).le, ?_⟩
  have hsmall : (s : ℝ) < gap / (error + 1) := hsmin.trans_le (min_le_right _ _)
  have hscaled : error * (s : ℝ) ≤ gap := by
    calc
      _ ≤ (error + 1) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.le
      _ ≤ gap := by
        rw [mul_comm]
        exact ((lt_div_iff₀ hdenom).mp hsmall).le
  have hmul := mul_le_mul_of_nonneg_right hscaled (pow_nonneg hs.le 14)
  push_cast
  dsimp only [error, gap] at hmul
  convert hmul using 1 <;> ring

/-- The order-sixteen remainder can be absorbed in the order-fifteen error. -/
theorem pow_sixteen_le_pow_fifteen {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    s^16 ≤ s^15 :=
  pow_le_pow_of_le_one hs hs₁ (by decide)

/-- The order-twenty-four remainder can be absorbed in the order-fifteen error. -/
theorem pow_twenty_four_le_pow_fifteen {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    s^24 ≤ s^15 :=
  pow_le_pow_of_le_one hs hs₁ (by decide)

end Capacity
