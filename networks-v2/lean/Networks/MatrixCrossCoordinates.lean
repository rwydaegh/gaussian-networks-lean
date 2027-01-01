import Networks.MatrixGlobal
import Networks.MatrixTransportGram

/-! Rectangular maps between distinct clock-level coordinates. -/

noncomputable section

namespace Networks.MatrixCross

open Matrix MatrixClock
open scoped Matrix

variable {N : ℕ} {P Q : Mat N}

/-- Extend a map using the chosen orthonormal coordinates on each side. -/
def extendBetween (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (M : Matrix (Fin c.dim) (Fin d.dim) ℝ) : Mat N := c.basis * M * d.basisᵀ

/-- Restrict an ambient map to the specified domain and range corners. -/
def compressBetween (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (V : Mat N) : Matrix (Fin c.dim) (Fin d.dim) ℝ := c.basisᵀ * V * d.basis

theorem extend_compress_between (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (V : Mat N) : extendBetween c d (compressBetween c d V) = P * V * Q := by
  calc
    _ = (c.basis * c.basisᵀ) * V * (d.basis * d.basisᵀ) := by
      simp only [extendBetween, compressBetween, Matrix.mul_assoc]
    _ = _ := by rw [c.range, d.range]

theorem extend_between_sub (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (X Y : Matrix (Fin c.dim) (Fin d.dim) ℝ) :
    extendBetween c d (X - Y) = extendBetween c d X - extendBetween c d Y := by
  simp only [extendBetween, Matrix.mul_sub, Matrix.sub_mul]

theorem extend_between_mul_left (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (X : Mat c.dim) (M : Matrix (Fin c.dim) (Fin d.dim) ℝ) :
    extendBetween c d (X * M) = c.extend X * extendBetween c d M := by
  calc
    _ = c.basis * X * (c.basisᵀ * c.basis) * M * d.basisᵀ := by
      simp only [c.isometry, Matrix.mul_one, extendBetween, Matrix.mul_assoc]
    _ = _ := by simp only [GraphCorner.Coordinates.extend, extendBetween, Matrix.mul_assoc]

theorem extend_between_mul_right (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (X : Mat d.dim) (M : Matrix (Fin c.dim) (Fin d.dim) ℝ) :
    extendBetween c d (M * X) = extendBetween c d M * d.extend X := by
  calc
    _ = c.basis * M * (d.basisᵀ * d.basis) * X * d.basisᵀ := by
      simp only [d.isometry, Matrix.mul_one, extendBetween, Matrix.mul_assoc]
    _ = _ := by simp only [GraphCorner.Coordinates.extend, extendBetween, Matrix.mul_assoc]

section OperatorNorm

open scoped Matrix.Norms.L2Operator

private theorem basis_opNorm_le (c : GraphCorner.Coordinates P) : ‖c.basis‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self c.basis
  rw [conjTranspose_eq_transpose_of_trivial, c.isometry] at h
  have h1 : ‖(1 : Mat c.dim)‖ ≤ 1 := contraction_one
  nlinarith only [h, h1, norm_nonneg c.basis]

theorem compressBetween_opNorm_le (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (V : Mat N) (hV : Contraction V) : MatrixTransport.opNorm (compressBetween c d V) ≤ 1 := by
  have hc : ‖c.basisᵀ‖ ≤ 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact basis_opNorm_le c
  have hV' : ‖V‖ ≤ 1 := hV
  have hcomp : ‖c.basisᵀ * V‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans (by
      exact (mul_le_mul hc hV' (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (Matrix.l2_opNorm_mul _ _).trans (by
    exact (mul_le_mul hcomp (basis_opNorm_le d) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

end OperatorNorm

open scoped Matrix.Norms.Frobenius

/-- Isometric coordinate embeddings preserve the unnormalized Frobenius norm. -/
theorem norm_isometric_sandwich {m n i j : Type*}
    [Fintype m] [Fintype n] [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (C : Matrix m i ℝ) (D : Matrix n j ℝ) (hC : Cᵀ * C = 1) (hD : Dᵀ * D = 1)
    (M : Matrix i j ℝ) : ‖C * M * Dᵀ‖ = ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Gram.frobenius_sq_eq_trace, Gram.frobenius_sq_eq_trace]
  have he : (C * M * Dᵀ)ᴴ * (C * M * Dᵀ) = D * (Mᴴ * M) * Dᵀ := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
    calc
      _ = D * Mᵀ * (Cᵀ * C) * M * Dᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hC, Matrix.mul_one, Matrix.mul_assoc]
  rw [he, trace_mul_comm (D * (Mᴴ * M)), ← Matrix.mul_assoc Dᵀ D, hD, Matrix.one_mul]

theorem norm_extend_between (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (M : Matrix (Fin c.dim) (Fin d.dim) ℝ) : ‖extendBetween c d M‖ = ‖M‖ :=
  norm_isometric_sandwich c.basis d.basis c.isometry d.isometry M

theorem norm_between_residual (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (X : Mat c.dim) (Y : Mat d.dim) (M : Matrix (Fin c.dim) (Fin d.dim) ℝ) :
    ‖X * M - M * Y‖ = ‖c.extend X * extendBetween c d M - extendBetween c d M * d.extend Y‖ := by
  rw [← extend_between_mul_left, ← extend_between_mul_right, ← extend_between_sub,
    norm_extend_between]

/-- Combine two branch estimates into a rectangular row without a dimension factor. -/
theorem norm_fromCols_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (X : Matrix m n ℝ) (Y : Matrix m k ℝ) : ‖fromCols X Y‖ ≤ ‖X‖ + ‖Y‖ := by
  have hsq : ‖fromCols X Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
    rw [Gram.frobenius_sq_eq_trace, Matrix.trace_mul_comm (fromCols X Y)ᴴ,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, trace_add,
      Matrix.trace_mul_comm X, Matrix.trace_mul_comm Y,
      ← Gram.frobenius_sq_eq_trace, ← Gram.frobenius_sq_eq_trace]
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [hsq]
  nlinarith only [mul_nonneg (norm_nonneg X) (norm_nonneg Y)]

/-- Combine two coordinate intertwiners with the same source and range. -/
theorem row_residual_le {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m m ℝ) (Y : Matrix n n ℝ) (M₀ M₁ : Matrix m n ℝ) :
    ‖X * fromCols M₀ M₁ - fromCols M₀ M₁ * fromBlocks Y 0 0 Y‖ ≤
      ‖X * M₀ - M₀ * Y‖ + ‖X * M₁ - M₁ * Y‖ := by
  simp only [mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add]
  have h : fromCols (X * M₀) (X * M₁) - fromCols (M₀ * Y) (M₁ * Y) =
      fromCols (X * M₀ - M₀ * Y) (X * M₁ - M₁ * Y) := by
    ext i j
    cases j <;> rfl
  rw [h]
  exact norm_fromCols_le _ _

/-- The two branches written in the actual coordinate spaces. -/
def coordinateRow (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (V₀ V₁ : Mat N) : Matrix (Fin c.dim) (Fin d.dim ⊕ Fin d.dim) ℝ :=
  fromCols (compressBetween c d V₀) (compressBetween c d V₁)

theorem coordinateRow_opNorm_le (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (V₀ V₁ : Mat N) (hV₀ : Contraction V₀) (hV₁ : Contraction V₁) :
    MatrixTransport.opNorm (coordinateRow c d V₀ V₁) ≤ Real.sqrt 2 := by
  have hI (m : ℕ) : Capacity.Edge.IsProjection (1 : Mat m) := ⟨transpose_one, Matrix.one_mul _⟩
  have h := MatrixTransport.compressed_row_opNorm_le 1 1 (compressBetween c d V₀)
    (compressBetween c d V₁) (hI c.dim) (hI d.dim) (compressBetween_opNorm_le c d V₀ hV₀)
    (compressBetween_opNorm_le c d V₁ hV₁)
  simpa only [Matrix.one_mul, Matrix.mul_one, coordinateRow] using h

/-- The two Gram errors keep exactly their norms when the ambient corners
are replaced by their actual coordinate spaces. -/
theorem coordinateRow_gram_eq (c : GraphCorner.Coordinates P) (d : GraphCorner.Coordinates Q)
    (V₀ V₁ : Mat N) :
    let M := coordinateRow c d V₀ V₁
    let B := fromCols (P * V₀ * Q) (P * V₁ * Q)
    ‖Mᴴ * M - 1‖ = ‖Bᴴ * B - fromBlocks Q 0 0 Q‖ ∧ ‖M * Mᴴ - 1‖ = ‖B * Bᴴ - P‖ := by
  let M := coordinateRow c d V₀ V₁
  let B := fromCols (P * V₀ * Q) (P * V₁ * Q)
  let D := fromBlocks d.basis 0 0 d.basis
  have hD : Dᵀ * D = 1 := by
    simp only [D, fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, zero_add, add_zero, d.isometry, fromBlocks_one]
  have hDD : D * Dᵀ = fromBlocks Q 0 0 Q := by
    simp only [D, fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, zero_add, add_zero, d.range]
  have hB : B = c.basis * M * Dᵀ := by
    have h : c.basis * M * Dᵀ = fromCols (extendBetween c d (compressBetween c d V₀))
        (extendBetween c d (compressBetween c d V₁)) := by
      simp only [D, M, coordinateRow, fromBlocks_transpose, transpose_zero, mul_fromCols,
        fromCols_mul_fromBlocks, Matrix.mul_zero, zero_add, add_zero, extendBetween]
    rw [h, extend_compress_between, extend_compress_between]
  have hsource : Bᴴ * B - fromBlocks Q 0 0 Q = D * (Mᴴ * M - 1) * Dᵀ := by
    have hgram : Bᴴ * B = D * (Mᴴ * M) * Dᵀ := by
      rw [hB]
      simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
      calc
        _ = D * Mᵀ * (c.basisᵀ * c.basis) * M * Dᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by simp only [c.isometry, Matrix.mul_one, Matrix.mul_assoc]
    rw [hgram, ← hDD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  have hrange : B * Bᴴ - P = c.extend (M * Mᴴ - 1) := by
    have hgram : B * Bᴴ = c.extend (M * Mᴴ) := by
      rw [hB]
      simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
      calc
        _ = c.basis * M * (Dᵀ * D) * Mᵀ * c.basisᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by simp only [hD, Matrix.mul_one, Matrix.mul_assoc, GraphCorner.Coordinates.extend]
    rw [hgram, c.extend_sub, c.extend_one]
  change ‖Mᴴ * M - 1‖ = ‖Bᴴ * B - fromBlocks Q 0 0 Q‖ ∧ ‖M * Mᴴ - 1‖ = ‖B * Bᴴ - P‖
  rw [hsource, hrange, norm_isometric_sandwich D D hD hD, Dove.frobenius_norm_extend]
  exact ⟨rfl, rfl⟩

#print axioms norm_between_residual
#print axioms coordinateRow_gram_eq

end Networks.MatrixCross
