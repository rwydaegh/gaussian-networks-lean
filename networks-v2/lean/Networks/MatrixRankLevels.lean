import Networks.MatrixRankReadout
import Networks.MatrixGlobalLocal

/-! Read ranks using the same rounded digit letters as the printed controller. -/

noncomputable section

namespace Networks.MatrixRank

open Matrix Capacity.Edge Networks.MatrixClock Networks.MatrixProgram
open scoped BigOperators Matrix Matrix.Norms.Frobenius

variable {N d k : ℕ} {Q ι κ : Type} [Fintype Q] [Fintype ι] [Fintype κ]

variable (pins : Pins d k ι) (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind)
  (period : ℕ) (x : Assignment N d k Q ι κ)
  (C : MatrixGlobal.RoundedClock (globalAssignment x)
    (MatrixGlobal.error p types period (globalAssignment x)))

/-- Use the rounded controller's actual target projections for the rank recursion. -/
def digitsOfLevels (hpins : pins.Valid types)
    (L : ∀ l, MatrixGlobal.LocalLevel p types period (globalAssignment x) C l) :
    DigitRegisters pins x C.levels.E (error pins p types period x) where
  T l j r := (L l).c.extend ((L l).model.X (pins.T j r))
  projection l j r := by
    apply (L l).c.extend_projection
    have h := (L l).letter_kind (pins.T j r)
    rw [hpins.2.2.1 j r] at h
    exact h
  close l j r := by
    apply ((L l).letter_close (pins.T j r)).trans
    unfold localityBudget MatrixGlobal.levelError
    have h := global_error_le pins p types period x
    have hδ : 0 ≤ error pins p types period x := Real.sqrt_nonneg _
    calc
      _ ≤ 32 * (2 : ℝ) ^ l * error pins p types period x := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h
          (by positivity : 0 ≤ (32 : ℝ) * (2 : ℝ) ^ l)
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith only [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) l) hδ]

/-- Recover one common rounded clock, its local controller models and the local
fractional ranks. The digit terms are precisely the rounded printed letters. -/
theorem exists_rank_levels (hperiod : 0 < period) (hpins : pins.Valid types)
    (hx : (system pins p types period).Valid x) :
    ∃ C : MatrixGlobal.RoundedClock (globalAssignment x)
        (MatrixGlobal.error p types period (globalAssignment x)),
      ∃ L : ∀ l, MatrixGlobal.LocalLevel p types period (globalAssignment x) C l,
        ∃ R : LocalRegisters pins x C.levels.E (error pins p types period x)
          (digitsOfLevels pins p types period x C hpins L),
          ∀ l j,
            |(2 : ℝ) ^ k * (R.F l j 0).trace -
              (∑ r : Fin k, (2 : ℝ) ^ (k - 1 - r.val) * ((L l).model.X (pins.T j r)).trace) -
              2 * (R.F (l + 1) j 0).trace| ≤
                4 * (2 : ℝ) ^ k * (12 * localityBudget (error pins p types period x) (l + 1)) ^ 2 := by
  obtain ⟨clock, hL⟩ := MatrixGlobal.exists_levels p types period hperiod (globalAssignment x)
    (valid_global pins p types period x hx)
  let L := fun l => Classical.choice (hL l)
  let D := digitsOfLevels pins p types period x clock hpins L
  obtain ⟨R⟩ := exists_local_registers pins p types period x hx clock D
  refine ⟨clock, L, R, fun l j => ?_⟩
  have h := level_digit_rank pins p types period x clock hx D R l j
  simpa only [D, digitsOfLevels, GraphCorner.Coordinates.trace_extend] using h

#print axioms exists_rank_levels

end Networks.MatrixRank
