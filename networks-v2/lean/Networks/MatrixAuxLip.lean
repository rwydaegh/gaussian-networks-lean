import Networks.MatrixCompressWords

/-! Dimension-free substitution bounds for expressions in auxiliary letters. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
open Matrix

namespace Networks.MatrixAux

/-- Each occurrence of a letter contributes its coefficient-weighted
allowance to the Frobenius error of an expression. -/
theorem lipschitz_with_size {V : Type} (p : Dove.Expr V) {n : ℕ}
    (X Y : V → Dove.Mat n) (hX : ∀ i, MatrixClock.Contraction (X i))
    (hY : ∀ i, MatrixClock.Contraction (Y i)) (e : ℝ)
    (hclose : ∀ i, ‖X i - Y i‖ ≤ e) :
    ‖p.eval X - p.eval Y‖ ≤ MatrixCompress.size p * e := by
  have hI : Capacity.Edge.IsProjection (1 : Dove.Mat n) :=
    ⟨transpose_one, one_mul _⟩
  have h := MatrixCompress.one_sided_eval_error_le
    (1 : Dove.Mat n) X Y e hI hX hY (fun i => one_mul (Y i)) (fun i => mul_one (Y i))
    (fun i => by simpa only [one_mul, mul_one, sub_self, norm_zero, zero_add] using hclose i) p
  simpa only [one_mul, MatrixCompress.evalWithUnit_one] using h.1

/-- Every fixed expression is Lipschitz on contraction assignments, with a
constant independent of dimension. -/
theorem lipschitz {V : Type} (p : Dove.Expr V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (X Y : V → Dove.Mat n),
      (∀ i, MatrixClock.Contraction (X i)) → (∀ i, MatrixClock.Contraction (Y i)) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, ‖X i - Y i‖ ≤ e) →
      ‖p.eval X - p.eval Y‖ ≤ C * e := by
  refine ⟨MatrixCompress.size p, MatrixCompress.size_nonneg p, ?_⟩
  intro n X Y hX hY e _he hclose
  exact lipschitz_with_size p X Y hX hY e hclose

end Networks.MatrixAux

#print axioms Networks.MatrixAux.lipschitz
