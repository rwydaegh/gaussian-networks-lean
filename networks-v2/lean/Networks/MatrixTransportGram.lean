import Networks.MatrixRect
import Capacity.Edges
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Rectangular Gram errors after compressing source and range projections. -/

noncomputable section

open scoped BigOperators Matrix
open Matrix Capacity.Edge

namespace Networks.MatrixTransport

section OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- Euclidean operator norm of a real map between finite coordinate spaces. -/
def opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) : ℝ := ‖X‖

theorem opNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    0 ≤ opNorm X := norm_nonneg _

theorem opNorm_adj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n ℝ) : opNorm Xᴴ = opNorm X := Matrix.l2_opNorm_conjTranspose X

private theorem opNorm_projection {m : Type*} [Fintype m] [DecidableEq m] {P : Matrix m m ℝ}
    (hP : IsProjection P) : opNorm P ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP.1, hP.2] at h
  change ‖P‖ ≤ 1
  nlinarith only [h, norm_nonneg P, sq_nonneg (‖P‖ - 1)]

private theorem opNorm_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv m ℝ).symm (X *ᵥ v)‖ ≤ opNorm X * ‖v‖ :=
  Matrix.l2_opNorm_mulVec X v

/-- Compressing two contractive branches gives a row of operator norm at most √2. -/
theorem compressed_row_opNorm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (P : Matrix m m ℝ) (Q : Matrix n n ℝ)
    (A B : Matrix m n ℝ) (hP : IsProjection P) (hQ : IsProjection Q)
    (hA : opNorm A ≤ 1) (hB : opNorm B ≤ 1) :
    opNorm (fromCols (P * A * Q) (P * B * Q)) ≤ Real.sqrt 2 := by
  let X := P * A * Q
  let Y := P * B * Q
  let W := fromCols X Y
  have hcomp (Z : Matrix m n ℝ) (hZ : opNorm Z ≤ 1) : ‖P * Z * Q‖ ≤ 1 := by
    have hPZ : ‖P * Z‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans
      (by simpa [opNorm] using mul_le_mul (opNorm_projection hP) hZ (norm_nonneg _) zero_le_one)
    exact (Matrix.l2_opNorm_mul _ _).trans
      (by simpa [opNorm] using mul_le_mul hPZ (opNorm_projection hQ) (norm_nonneg _) zero_le_one)
  have hX : ‖X‖ ≤ 1 := hcomp A hA
  have hY : ‖Y‖ ≤ 1 := hcomp B hB
  have hadj (Z : Matrix m n ℝ) (hZ : ‖Z‖ ≤ 1) : ‖Z * Zᴴ‖ ≤ 1 := by
    apply (Matrix.l2_opNorm_mul Z Zᴴ).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    simpa using mul_le_mul hZ hZ (norm_nonneg _) zero_le_one
  have hW : W * Wᴴ = X * Xᴴ + Y * Yᴴ := by
    simp only [W, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self Wᴴ
  rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, hW] at hs
  change ‖W‖ ≤ Real.sqrt 2
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num), pow_two, ← hs]
  exact (norm_add_le _ _).trans (by linarith only [hadj X hX, hadj Y hY])

end OperatorNorm

open scoped Matrix.Norms.Frobenius

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]

private def column (X : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m :=
  (EuclideanSpace.equiv m ℝ).symm (fun i => X i j)

omit [DecidableEq m] [DecidableEq n] in
private theorem frobenius_sq_cols (X : Matrix m n ℝ) : ‖X‖ ^ 2 = ∑ j, ‖column X j‖ ^ 2 := by
  change ‖WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => X i j))‖ ^ 2 = _
  simp_rw [column, EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_comm

omit [DecidableEq m] [DecidableEq p] in
private theorem frobenius_mul_left (X : Matrix m n ℝ) (Y : Matrix n p ℝ) :
    ‖X * Y‖ ≤ opNorm X * ‖Y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (opNorm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, frobenius_sq_cols, frobenius_sq_cols, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (opNorm_nonneg _) (norm_nonneg _))).mpr
  exact opNorm_mulVec X (column Y j)

omit [DecidableEq m] in
private theorem frobenius_mul_right (X : Matrix m n ℝ) (Y : Matrix n p ℝ) :
    ‖X * Y‖ ≤ ‖X‖ * opNorm Y := by
  rw [← frobenius_norm_conjTranspose (X * Y), conjTranspose_mul]
  simpa only [frobenius_norm_conjTranspose, opNorm_adj, mul_comm] using
    frobenius_mul_left Yᴴ Xᴴ

omit [DecidableEq n] in
/-- Left orthogonal projection can only decrease the Frobenius norm. -/
theorem projection_mul_left_le (P : Matrix m m ℝ) (X : Matrix m n ℝ) (hP : IsProjection P) :
    ‖P * X‖ ≤ ‖X‖ := by
  refine (frobenius_mul_left P X).trans ?_
  simpa using mul_le_mul_of_nonneg_right (opNorm_projection hP) (norm_nonneg X)

omit [DecidableEq m] in
/-- Right orthogonal projection can only decrease the Frobenius norm. -/
theorem projection_mul_right_le (X : Matrix m n ℝ) (Q : Matrix n n ℝ) (hQ : IsProjection Q) :
    ‖X * Q‖ ≤ ‖X‖ := by
  refine (frobenius_mul_right X Q).trans ?_
  simpa using mul_le_mul_of_nonneg_left (opNorm_projection hQ) (norm_nonneg X)

private theorem source_compression (M : Matrix m n ℝ) (P : Matrix m m ℝ)
    (Q E : Matrix n n ℝ) (hP : IsProjection P) (hQ : IsProjection Q) (hEQ : E * Q = Q) :
    ‖(P * M * Q)ᴴ * (P * M * Q) - Q‖ ≤ ‖Mᴴ * M - E‖ + opNorm M * ‖P * M - M * Q‖ := by
  let D := P * M - M * Q
  have hPstar : Pᴴ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.1
  have hQstar : Qᴴ = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.1
  have hform : (P * M * Q)ᴴ * (P * M * Q) - Q =
      Q * (Mᴴ * M - E) * Q + Q * (Mᴴ * (D * Q)) := by
    simp only [D, conjTranspose_mul, hPstar, hQstar, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, hEQ, hQ.2]
    rw [← Matrix.mul_assoc P P (M * Q), hP.2]
    abel
  rw [hform]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (projection_mul_right_le _ Q hQ).trans (projection_mul_left_le Q _ hQ)
  · refine (projection_mul_left_le Q _ hQ).trans ((frobenius_mul_left _ _).trans ?_)
    rw [opNorm_adj]
    exact mul_le_mul_of_nonneg_left (projection_mul_right_le D Q hQ) (opNorm_nonneg M)

/-- Compress a rectangular map between two selected projections. Each resulting Gram
error is bounded by the initial Gram error and one intertwiner times the operator norm. -/
theorem compressed_grams (M : Matrix m n ℝ) (P F : Matrix m m ℝ) (Q E : Matrix n n ℝ)
    (hP : IsProjection P) (hQ : IsProjection Q) (hF' : F * P = P) (hE' : E * Q = Q) :
    ‖(P * M * Q)ᴴ * (P * M * Q) - Q‖ ≤ ‖Mᴴ * M - E‖ + opNorm M * ‖P * M - M * Q‖ ∧
      ‖(P * M * Q) * (P * M * Q)ᴴ - P‖ ≤ ‖M * Mᴴ - F‖ + opNorm M * ‖P * M - M * Q‖ := by
  refine ⟨source_compression M P Q E hP hQ hE', ?_⟩
  have hPstar : Pᴴ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.1
  have hQstar : Qᴴ = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.1
  have hstar : Q * Mᴴ * P = (P * M * Q)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, hPstar, hQstar, Matrix.mul_assoc]
  have hnorm : ‖Q * Mᴴ - Mᴴ * P‖ = ‖P * M - M * Q‖ := by
    rw [← frobenius_norm_conjTranspose (Q * Mᴴ - Mᴴ * P), conjTranspose_sub,
      conjTranspose_mul, conjTranspose_mul, hPstar, hQstar, conjTranspose_conjTranspose,
      norm_sub_rev]
  have h := source_compression Mᴴ Q P F hQ hP hF'
  simpa only [hstar, conjTranspose_conjTranspose, opNorm_adj, hnorm] using h

end Networks.MatrixTransport
