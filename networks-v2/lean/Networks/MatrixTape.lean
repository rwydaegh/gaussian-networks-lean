import Networks.MatrixTapeDomain

/-! A clock path and exact output letters give an exact solution of the
finite rational controller list. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Networks.MatrixClock Networks.MatrixPrintWords
open scoped Matrix Matrix.Norms.Frobenius

variable {d n T : ℕ} {Q ι κ : Type}

set_option maxHeartbeats 1500000 in
/-- The stationary equations imply that the corresponding syntax evaluates to zero. -/
theorem eval_eq_of_output_rows {f : Fixed Q ι κ} {m : Local d Q ι κ}
    (h : m.OutputRows (f.control T) T 0) :
    ∀ j, (f.residual j).eval (Fixed.assignment m T) = 0 := by
  intro j
  cases j with
  | clockFlag =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.comp, sub_smul] using
      norm_le_zero_iff.mp h.clock_flag
  | clockUpdate =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.adv, Local.advance] using
      norm_le_zero_iff.mp h.clock_update
  | initialState =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.comp, Fixed.adv, Local.advance, Fixed.control] using
      norm_le_zero_iff.mp h.initial_state
  | nextState q b =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.comp, Fixed.adv, Local.advance, Fixed.control] using
      norm_le_zero_iff.mp (h.next_state q b)
  | counterInit i =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.adv, Local.advance, Fixed.control] using
      norm_le_zero_iff.mp (h.counter_initial i)
  | counterUpdate i q b =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.adv, Local.advance, Fixed.control, smul_mul_assoc] using
      norm_le_zero_iff.mp (h.counter_update i q b)
  | zeroTest i =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment] using norm_le_zero_iff.mp (h.zero_test i)
  | positiveTest i =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.comp] using norm_le_zero_iff.mp (h.positive_test i)
  | counterCommFlag i =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.bracket] using norm_le_zero_iff.mp (h.counter_comm_flag i)
  | counterCommState i q =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.bracket] using norm_le_zero_iff.mp (h.counter_comm_state i q)
  | counterCommZero i j =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.bracket] using norm_le_zero_iff.mp (h.counter_comm_zero i j)
  | clockCommFlag =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.bracket] using norm_le_zero_iff.mp h.clock_comm_flag
  | clockCommState q =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.bracket] using norm_le_zero_iff.mp (h.clock_comm_state q)
  | clockCommZero j =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.bracket] using norm_le_zero_iff.mp (h.clock_comm_zero j)
  | letterComm l =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.bracket] using norm_le_zero_iff.mp (h.comm l)
  | resetZ =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.adv, Local.advance] using norm_le_zero_iff.mp h.resetZ
  | resetY =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.adv, Local.advance] using norm_le_zero_iff.mp h.resetY
  | writeZ q b =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.adv, Local.advance, Fixed.control] using
      norm_le_zero_iff.mp (h.writeZ q b)
  | writeY q b =>
    simpa [Fixed.residual, Dove.Expr.eval, Fixed.assignment, Fixed.adv, Local.advance, Fixed.control, smul_mul_assoc] using
      norm_le_zero_iff.mp (h.writeY q b)
  | test q b =>
    cases ht : f.output q b with
    | clear =>
      simpa [Fixed.residual, ht, Dove.Expr.eval, Fixed.assignment] using norm_le_zero_iff.mp (h.test q b ht)
    | idle | letter | term => simp [Fixed.residual, ht, Dove.Expr.eval]

/-- The finite rational list has an exact model on `d*T` dimensions.
The original `d`-dimensional letters act identically on every slot. -/
theorem exact_residuals [NeZero T] {f : Fixed Q ι κ} {w : Path (f.control T) n T}
    (hw : Admissible w) (X : ι → Mat d) (hX : ∀ i, Contraction (X i)) (hs : Solves w X) :
    Fixed.Valid (localOfPath w X) ∧
      ∀ j, (f.residual j).eval (Fixed.assignment (localOfPath w X) T) = 0 :=
  ⟨valid w X hX, eval_eq_of_output_rows (output_rows hw hX hs)⟩

end Networks.MatrixProgram.Tape

#print axioms Networks.MatrixProgram.Tape.exact_residuals
#print axioms Networks.MatrixProgram.Tape.output_rows
#print axioms Networks.MatrixProgram.Tape.clockShift_advance
