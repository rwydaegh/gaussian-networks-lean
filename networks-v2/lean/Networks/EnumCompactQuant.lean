import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rounding inward on every coordinate preserves the energy of a peak code
as an upper bound. The integer label is used with the discrete topology. -/

noncomputable section
namespace Networks.Enum

def qIndex (k : ℕ) (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x * ((k : ℝ) + 1)⌋ else -⌊-x * ((k : ℝ) + 1)⌋

def q (k : ℕ) (x : ℝ) : ℚ := (qIndex k x : ℚ) / ((k : ℚ) + 1)

theorem measurable_qIndex (k : ℕ) : Measurable (qIndex k) := by
  apply Measurable.ite (measurableSet_le measurable_const measurable_id)
  · exact (measurable_id.mul_const _).floor
  · exact ((measurable_id.neg.mul_const _).floor).neg

theorem measurable_q (k : ℕ) : Measurable (q k) :=
  (measurable_of_countable (fun z : ℤ => (z : ℚ) / ((k : ℚ) + 1))).comp
    (measurable_qIndex k)

theorem q_cast (k : ℕ) (x : ℝ) :
    (q k x : ℝ) = (qIndex k x : ℝ) / ((k : ℝ) + 1) := by
  simp [q]

theorem q_abs (k : ℕ) (x : ℝ) : |(q k x : ℝ)| ≤ |x| := by
  have hp : 0 < (k : ℝ) + 1 := by positivity
  rw [q_cast, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  by_cases hx : 0 ≤ x
  · rw [qIndex, ite_eq_left hx, abs_of_nonneg hx]
    have hn : (0 : ℝ) ≤ (⌊x * ((k : ℝ) + 1)⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hx hp.le)
    rw [abs_of_nonneg hn]
    exact Int.floor_le _
  · rw [qIndex, ite_eq_right hx, Int.cast_neg, abs_neg, abs_of_neg (not_le.mp hx)]
    have hn : (0 : ℝ) ≤ (⌊-x * ((k : ℝ) + 1)⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (neg_nonneg.mpr (not_le.mp hx).le) hp.le)
    rw [abs_of_nonneg hn]
    exact Int.floor_le _

theorem q_error (k : ℕ) (x : ℝ) :
    |(q k x : ℝ) - x| ≤ 1 / ((k : ℝ) + 1) := by
  have hp : 0 < (k : ℝ) + 1 := by positivity
  rw [q_cast]
  rw [le_div_iff₀ hp, show ∀ y : ℝ, |y| * ((k : ℝ) + 1) = |y * ((k : ℝ) + 1)| by simp [abs_mul, abs_of_pos hp], sub_mul, div_mul_cancel₀ _ hp.ne']
  by_cases hx : 0 ≤ x
  · rw [qIndex, ite_eq_left hx]
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x * ((k : ℝ) + 1))],
      by linarith [Int.floor_le (x * ((k : ℝ) + 1))]⟩
  · rw [qIndex, ite_eq_right hx, Int.cast_neg]
    exact abs_le.mpr ⟨by linarith [Int.floor_le (-x * ((k : ℝ) + 1))],
      by linarith [Int.lt_floor_add_one (-x * ((k : ℝ) + 1))]⟩

end Networks.Enum
