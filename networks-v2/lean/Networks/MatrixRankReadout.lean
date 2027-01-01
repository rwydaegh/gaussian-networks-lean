import Networks.MatrixRankLocal
import Networks.MatrixRankCarry

/-! Read the rank digit recursion directly from the ambient polynomial system. -/

noncomputable section

namespace Networks.MatrixRank

open Matrix Capacity.Edge Networks.MatrixClock Networks.MatrixProgram
open scoped BigOperators Matrix Matrix.Norms.Frobenius

variable {N d k : ℕ} {Q ι κ : Type} [Fintype Q] [Fintype ι] [Fintype κ]

abbrev roundedBranch (x : Assignment N d k Q ι κ) {δ : ℝ}
    (C : MatrixGlobal.RoundedClock (globalAssignment x) δ) (s : Fin 2) : Mat N :=
  clockBranch (x (.global .root)) (C.W s)

abbrev compressedRow (x : Assignment N d k Q ι κ) {δ : ℝ}
    (C : MatrixGlobal.RoundedClock (globalAssignment x) δ) (l : ℕ) : MatrixClock.Row N :=
  compressedClockRow C.levels (roundedBranch x C 0) (roundedBranch x C 1) l

variable (pins : Pins d k ι) (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind)
  (period : ℕ) (x : Assignment N d k Q ι κ)
  (C : MatrixGlobal.RoundedClock (globalAssignment x)
    (MatrixGlobal.error p types period (globalAssignment x)))

set_option maxHeartbeats 950000 in
/-- The ambient carry row gives a quadratic comparison of the last fraction
of the current level and twice the first fraction of the next. -/
theorem level_carry_grams (hx : (system pins p types period).Valid x)
    (D : DigitRegisters pins x C.levels.E (error pins p types period x))
    (R : LocalRegisters pins x C.levels.E (error pins p types period x) D)
    (l : ℕ) (j : Fin d) :
    let Y := compressedRow x C l * fromBlocks (R.F (l + 1) j 0) 0 0 (R.F (l + 1) j 0)
    let e := localityBudget (error pins p types period x) (l + 1)
    ‖Yᴴ * Y - fromBlocks (R.F (l + 1) j 0) 0 0 (R.F (l + 1) j 0)‖ ≤ e ∧
      ‖Y * Yᴴ - R.F l j (Fin.last k)‖ ≤ 12 * e := by
  let δ := error pins p types period x
  let E := C.levels.E
  let V := branchValue x
  let W := roundedBranch x C
  let e := localityBudget δ (l + 1)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hδg := global_error_le pins p types period x
  have hP : IsProjection (x (.global .root)) := hx (.global .root)
  have hSV := contraction_complement hP
  have hV (s : Fin 2) : Contraction (V s) := by
    change Contraction ((MatrixGlobal.branch s).eval (globalAssignment x))
    rw [MatrixGlobal.eval_branch]
    exact (MatrixGlobal.kind_contraction (hx (.global (.branch s)))).mul hSV
  have hW (s : Fin 2) : Contraction (W s) := (MatrixGlobal.unitary_contraction (C.W s)).mul hSV
  have hpow : (1 : ℝ) ≤ 2 ^ (l + 2) := one_le_pow₀ (by norm_num)
  have hδe : δ ≤ e := by
    have hb : (1 : ℝ) ≤ 32 * 2 ^ (l + 2) := by linarith
    simpa [e, localityBudget] using mul_le_mul_of_nonneg_right hb hδ
  have hloc : localityBudget δ l ≤ e := by
    have hb : e = 2 * localityBudget δ l := by simp [e, localityBudget, pow_succ]; ring
    have hnonneg : 0 ≤ localityBudget δ l := by unfold localityBudget; positivity
    linarith only [hb, hnonneg]
  have hclose (s : Fin 2) : ‖V s - W s‖ ≤ e := by
    have hclose₀ : ‖x (.global (.branch s)) - (C.W s : Mat N)‖ ≤ δ := by
      rw [norm_sub_rev]
      exact (C.branch_close s).trans hδg
    have hd : V s - W s = (x (.global (.branch s)) - (C.W s : Mat N)) * (1 - x (.global .root)) := by
      simp only [V, W, branchValue, MatrixGlobal.eval_branch, globalAssignment,
        Function.comp_apply, clockBranch, sub_mul]
    rw [hd]
    exact ((mul_right_le hSV _).trans hclose₀).trans hδe
  have hshift (s : Fin 2) : ‖E l * W s - W s * E (l + 1)‖ ≤ e := by
    have hh := C.levels.shift (W s) (hW s) l
    have hh' : ‖E l * W s - W s * E (l + 1)‖ ≤ (2 : ℝ) ^ (l + 1) * (6 * δ + 3 * (6 * δ)) := by
      refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
      · simpa only [MatrixGlobal.eval_clock, W, roundedBranch, globalAssignment, Function.comp_apply, δ] using (C.branch_shift s).trans
          (mul_le_mul_of_nonneg_left hδg (by norm_num : (0 : ℝ) ≤ 6))
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [MatrixGlobal.eval_clock] using C.round_error.trans
          (mul_le_mul_of_nonneg_left hδg (by norm_num : (0 : ℝ) ≤ 6))
    unfold e localityBudget
    rw [show l + 1 + 1 = (l + 1) + 1 from rfl, pow_succ]
    nlinarith only [hh', mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (l + 1)) hδ]
  have hgram : ‖(compressedRow x C l)ᴴ * compressedRow x C l - fromBlocks (E (l + 1)) 0 0 (E (l + 1))‖ ≤ e := by
    refine (C.grams l).2.1.trans ?_
    unfold levelGramBudget e localityBudget
    rw [show l + 4 = (l + 2) + 2 from rfl, pow_add]
    have hb : (1 + (2 : ℝ) ^ (l + 2) * 2 ^ 2) * 6 ≤ 32 * 2 ^ (l + 2) := by
      norm_num
      linarith only [hpow]
    calc
      _ ≤ (1 + (2 : ℝ) ^ (l + 2) * 2 ^ 2) * (6 * δ) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hb hδ
  have hraw : ‖x (.fraction j (Fin.last k)) -
      (V 0 * x (.fraction j 0) * (V 0)ᵀ + V 1 * x (.fraction j 0) * (V 1)ᵀ)‖ ≤ e := by
    have h := (row_le_error pins p types period x (.carry j)).trans hδe
    simpa only [eval_carry, ambientClockRow, fromCols_mul_fromBlocks, mul_zero, add_zero,
      zero_add, conjTranspose_eq_transpose_of_trivial, transpose_fromCols, fromCols_mul_fromRows, V] using h
  exact compressed_carry_grams (E l) (E (l + 1)) (V 0) (V 1) (W 0) (W 1)
    (x (.fraction j 0)) (x (.fraction j (Fin.last k))) (R.F (l + 1) j 0) (R.F l j (Fin.last k))
    (C.levels.projection l) (C.levels.projection (l + 1)) (R.projection (l + 1) j 0) (R.supported (l + 1) j 0)
    (hV 0) (hV 1) (hW 0) (hW 1) (contraction_projection (hx (.fraction j 0)))
    (hclose 0) (hclose 1) (hshift 0) (hshift 1) hraw (R.close (l + 1) j 0)
    ((R.close l j (Fin.last k)).trans hloc) hgram

/-- The ambient rank rows imply the full digit recurrence on each level. -/
theorem level_digit_rank (hx : (system pins p types period).Valid x)
    (D : DigitRegisters pins x C.levels.E (error pins p types period x))
    (R : LocalRegisters pins x C.levels.E (error pins p types period x) D) (l : ℕ) (j : Fin d) :
    |(2 : ℝ) ^ k * (R.F l j 0).trace -
      (∑ r : Fin k, (2 : ℝ) ^ (k - 1 - r.val) * (D.T l j r).trace) - 2 * (R.F (l + 1) j 0).trace| ≤
      4 * (2 : ℝ) ^ k * (12 * localityBudget (error pins p types period x) (l + 1)) ^ 2 := by
  let δ := error pins p types period x
  let e := localityBudget δ (l + 1)
  let B := fun r => squareMap (fun s t => C.levels.E l * x (.split j r s t) * C.levels.E l)
  let Y := compressedRow x C l * fromBlocks (R.F (l + 1) j 0) 0 0 (R.F (l + 1) j 0)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have h₀ : 0 ≤ localityBudget δ l := by unfold localityBudget; positivity
  have he : e = 2 * localityBudget δ l := by simp [e, localityBudget, pow_succ]; ring
  have hsplit : 8 * localityBudget δ l ≤ 12 * e := by linarith only [he, h₀]
  have hcarry := level_carry_grams pins p types period x C hx D R l j
  have hcarry' : e ≤ 12 * e := by linarith only [he, h₀]
  exact fin_digit_rank (R.F l j) (D.T l j) (R.F (l + 1) j 0) B Y
    (R.projection l j) (D.projection l j) (R.projection (l + 1) j 0) (by linarith only [he, h₀])
    (fun r => (R.split_grams l j r).1.trans hsplit)
    (fun r => (R.split_grams l j r).2.trans hsplit) (hcarry.1.trans hcarry') hcarry.2

#print axioms level_digit_rank

end Networks.MatrixRank
