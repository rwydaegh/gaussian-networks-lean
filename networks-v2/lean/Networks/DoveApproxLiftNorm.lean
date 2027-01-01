import Networks.DoveLift
import Networks.DoveDecode

/-! The two off-diagonal placements preserve the Frobenius error at their volume ratio. -/

namespace Networks.Dove

open Matrix
open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Blocks (ι : Type*) := Matrix (Fin 3) (Fin 3) (Matrix ι ι ℝ)

private def flatten : Blocks ι ≃ₐ[ℝ] LiftMatrix ι :=
  Matrix.compAlgEquiv (Fin 3) ι ℝ ℝ

private theorem flatten_transpose (M : Blocks ι) :
    (flatten M)ᵀ = flatten Mᴴ := by
  apply Matrix.ext
  intro i j
  change M j.1 i.1 j.2 i.2 = (M j.1 i.1)ᴴ i.2 j.2
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply]

private def put (i j : Fin 3) : Matrix ι ι ℝ →ₗ[ℝ] LiftMatrix ι :=
  flatten.toLinearMap.comp (Matrix.singleLinearMap ℝ i j)

private theorem put_apply (i j : Fin 3) (A : Matrix ι ι ℝ) :
    put i j A = flatten (Matrix.single i j A) := rfl

private theorem put_transpose (i j : Fin 3) (A : Matrix ι ι ℝ) :
    (put i j A)ᵀ = put j i Aᵀ := by
  rw [put_apply, flatten_transpose, Matrix.conjTranspose_single, put_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem put_mul (i j k : Fin 3) (A B : Matrix ι ι ℝ) :
    put i j A * put j k B = put i k (A * B) := by
  simp only [put_apply, ← map_mul, Matrix.single_mul_single_same]

private theorem put_mul_of_ne {j k : Fin 3} (h : j ≠ k) (i l : Fin 3)
    (A B : Matrix ι ι ℝ) :
    put i j A * put k l B = 0 := by
  simp only [put_apply, ← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ h, map_zero]

private def offDiag (i j : Fin 3) : Matrix ι ι ℝ →ₗ[ℝ] LiftMatrix ι :=
  put i j + (put j i).comp (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap

private theorem offDiag_apply (i j : Fin 3) (A : Matrix ι ι ℝ) :
    offDiag i j A = put i j A + put j i Aᵀ := rfl

private theorem trace_put_diag (i : Fin 3) (A : Matrix ι ι ℝ) :
    (put i i A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> simp (config := {decide := true}) [put_apply, flatten]

private theorem sqNorm_offDiag (A : Matrix ι ι ℝ) :
    Capacity.Edge.sqNorm (offDiag 0 1 A) = (2 / 3 : ℝ) * Capacity.Edge.sqNorm A := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hs : (offDiag 0 1 A)ᵀ = offDiag 0 1 A := by
    simp only [offDiag_apply, transpose_add, put_transpose, transpose_transpose, add_comm]
  have hp : offDiag 0 1 A * offDiag 0 1 A = put 0 0 (A * Aᵀ) + put 1 1 (Aᵀ * A) := by
    simp only [offDiag_apply, add_mul, mul_add, put_mul, put_mul_of_ne h01,
      put_mul_of_ne h01.symm, zero_add, add_comm]
  unfold Capacity.Edge.sqNorm
  rw [hs, hp]
  simp only [Capacity.Edge.tau, Matrix.trace_add, trace_put_diag, Matrix.trace_mul_comm A Aᵀ,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  norm_num
  ring

private theorem affine_offDiag {V : Type} {m : ℕ} (Y : Word V → Mat m) (row : Affine V) :
    Affine.algebraEval (fun w => offDiag 0 1 (Y w)) row = offDiag 0 1 (row.eval Y) := by
  induction row with
  | nil => simp [Affine.algebraEval, Affine.eval]
  | cons t row ih =>
    rcases t with ⟨q, w⟩
    simp only [Affine.algebraEval, Affine.eval, ih, map_add, map_smul]
    rw [Rat.cast_smul_eq_qsmul]

/-- Embedding an affine word residual in the first two off-diagonal positions
multiplies its normalized squared Frobenius norm by two thirds. -/
theorem threeCornerLift_affine_sqNorm {V : Type} {m : ℕ} (Y : Word V → Mat m)
    (hY : ∀ w, (Y w)ᵀ * Y w = 1 ∧ Y w * (Y w)ᵀ = 1) (u v : Word V) (hu : Y u = 1)
    (R : Mat m) (hR : Capacity.Edge.IsProjection R) (hv : Y v = (2 : ℝ) • R - 1)
    (row : Affine V) :
    Capacity.Edge.sqNorm (Affine.algebraEval (fun w =>
      (threeCornerLift Y hY u v hu R hR hv).T 0 1 w) row) =
      (2 / 3 : ℝ) * Capacity.Edge.sqNorm (row.eval Y) := by
  change Capacity.Edge.sqNorm (Affine.algebraEval (fun w => offDiag 0 1 (Y w)) row) = _
  rw [affine_offDiag, sqNorm_offDiag]

end

end Networks.Dove
