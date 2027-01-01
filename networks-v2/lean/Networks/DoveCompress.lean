import Networks.DoveQuotient
import Networks.GraphCorner
import Mathlib.Algebra.Star.StarAlgHom

/-! Coordinate maps for projection corners of the uniform-error quotient. -/

namespace Networks.Dove

noncomputable section

open scoped Matrix

section OperatorNorm

open scoped Matrix.Norms.L2Operator

private theorem basis_norm_le_one {d : ℕ} {A : SquareMatrix d}
    (c : GraphCorner.Coordinates A) : ‖c.basis‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self c.basis
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, c.isometry] at h
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [pow_two, ← h, one_pow]
  exact opNorm_one_le

private theorem opNorm_sandwich_le {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ)
    (hW : ‖W‖ ≤ 1) (X : SquareMatrix s) : opNorm (W * X * Wᵀ) ≤ opNorm X := by
  have hWt : ‖Wᵀ‖ ≤ 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose W).le.trans hW
  rw [opNorm, Matrix.l2_opNorm_toEuclideanCLM, opNorm, Matrix.l2_opNorm_toEuclideanCLM]
  calc
    ‖W * X * Wᵀ‖ ≤ ‖W * X‖ * ‖Wᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖W‖ * ‖X‖) * ‖Wᵀ‖ := mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖W‖ * ‖X‖ := mul_le_of_le_one_right
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hWt
    _ ≤ ‖X‖ := mul_le_of_le_one_left (norm_nonneg _) hW

theorem opNorm_extend_le {d : ℕ} {A : SquareMatrix d} (c : GraphCorner.Coordinates A)
    (X : SquareMatrix c.dim) : opNorm (c.extend X) ≤ opNorm X :=
  opNorm_sandwich_le c.basis (basis_norm_le_one c) X

theorem opNorm_compress_le {d : ℕ} {A : SquareMatrix d} (c : GraphCorner.Coordinates A)
    (X : SquareMatrix d) : opNorm (c.compress X) ≤ opNorm X := by
  have h : ‖c.basisᵀ‖ ≤ 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose c.basis).le.trans (basis_norm_le_one c)
  simpa only [GraphCorner.Coordinates.compress, Matrix.transpose_transpose] using
    opNorm_sandwich_le c.basisᵀ h X

end OperatorNorm

open scoped Matrix.Norms.Frobenius

private theorem frobenius_sq_eq_trace {d : ℕ} (A : SquareMatrix d) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  simp only [pow_two]

/-- Extending by zero in orthonormal coordinates preserves unnormalized Frobenius norm. -/
theorem frobenius_norm_extend {d : ℕ} {A : SquareMatrix d} (c : GraphCorner.Coordinates A)
    (X : SquareMatrix c.dim) : ‖c.extend X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_sq_eq_trace, frobenius_sq_eq_trace, ← c.extend_transpose, ← c.extend_mul,
    c.trace_extend]

variable {I : Type*} {n : I → ℕ} {E : MatrixFamily n}
variable (c : ∀ i, GraphCorner.Coordinates (E i))

/-- Extend each coordinate matrix by zero on the orthogonal complement of its corner. -/
def extendFamily (X : BoundedFamily (fun i => (c i).dim)) : BoundedFamily n :=
  boundedMk (fun i => (c i).extend (X.atIndex i)) (by
    obtain ⟨C, hC, hX⟩ := X.property
    exact ⟨C, hC, fun i => (opNorm_extend_le (c i) (X.atIndex i)).trans (hX i)⟩)

@[simp] theorem extendFamily_atIndex (X : BoundedFamily (fun i => (c i).dim)) (i : I) :
    (extendFamily c X).atIndex i = (c i).extend (X.atIndex i) := rfl

/-- Compress each ambient matrix to the coordinates of its projection corner. -/
def compressFamily (X : BoundedFamily n) : BoundedFamily (fun i => (c i).dim) :=
  boundedMk (fun i => (c i).compress (X.atIndex i)) (by
    obtain ⟨C, hC, hX⟩ := X.property
    exact ⟨C, hC, fun i => (opNorm_compress_le (c i) (X.atIndex i)).trans (hX i)⟩)

@[simp] theorem compressFamily_atIndex (X : BoundedFamily n) (i : I) :
    (compressFamily c X).atIndex i = (c i).compress (X.atIndex i) := rfl

/-- Extension preserves the rational star algebra operations and sends the identity
of the smaller algebra to the projection onto the corner. -/
def extendFamilyHom : BoundedFamily (fun i => (c i).dim) →⋆ₙₐ[ℚ] BoundedFamily n where
  toFun := extendFamily c
  map_zero' := by
    apply Subtype.ext
    funext i
    exact (c i).extend_zero
  map_add' X Y := by
    apply Subtype.ext
    funext i
    exact (c i).extend_add (X.atIndex i) (Y.atIndex i)
  map_mul' X Y := by
    apply Subtype.ext
    funext i
    exact (c i).extend_mul (X.atIndex i) (Y.atIndex i)
  map_star' X := by
    apply Subtype.ext
    funext i
    change (c i).extend (star (X.atIndex i)) = star ((c i).extend (X.atIndex i))
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (c i).extend_transpose (X.atIndex i)
  map_smul' q X := by
    apply Subtype.ext
    funext i
    change (c i).extend (q • X.atIndex i) = q • (c i).extend (X.atIndex i)
    simp only [GraphCorner.Coordinates.extend, Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem extendFamilyHom_apply (X : BoundedFamily (fun i => (c i).dim)) :
    extendFamilyHom c X = extendFamily c X := rfl

theorem extendFamily_trace (X : BoundedFamily (fun i => (c i).dim)) (i : I) :
    ((extendFamily c X).atIndex i).trace = (X.atIndex i).trace :=
  (c i).trace_extend (X.atIndex i)

theorem extendFamily_norm (X : BoundedFamily (fun i => (c i).dim)) (i : I) :
    ‖(extendFamily c X).atIndex i‖ = ‖X.atIndex i‖ :=
  frobenius_norm_extend (c i) (X.atIndex i)

theorem extendFamily_error_iff (ε : I → ℝ) (X Y : BoundedFamily (fun i => (c i).dim)) :
    UniformError ε (extendFamily c X) (extendFamily c Y) ↔ UniformError ε X Y := by
  simp only [UniformError, extendFamily_atIndex, ← GraphCorner.Coordinates.extend_sub,
    frobenius_norm_extend]

include c in
theorem coordinate_projection (i : I) : Capacity.Edge.IsProjection (E i) := by
  rw [← (c i).extend_one]
  exact (c i).extend_projection ⟨Matrix.transpose_one, Matrix.one_mul _⟩

theorem extendFamily_one : extendFamily c 1 = boundedProjection E (coordinate_projection c) := by
  apply Subtype.ext
  funext i
  exact (c i).extend_one

theorem extendFamily_compressFamily (X : BoundedFamily n) :
    extendFamily c (compressFamily c X) = extendFamily c 1 * X * extendFamily c 1 := by
  apply Subtype.ext
  funext i
  change (c i).extend ((c i).compress (X.atIndex i)) =
    (c i).extend 1 * X.atIndex i * (c i).extend 1
  rw [(c i).extend_one, (c i).extend_compress]

variable (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)

/-- The corner inclusion descends isometrically on representatives to the error quotient. -/
def extendQuotient :
    ErrorQuotient (fun i => (c i).dim) ε hε →⋆ₙₐ[ℚ] ErrorQuotient n ε hε where
  toFun := Quotient.map' (extendFamily c) (fun _ _ h => (extendFamily_error_iff c ε _ _).mpr h)
  map_zero' :=
    congrArg (quotientMap ε hε) (map_zero (extendFamilyHom c))
  map_add' x y := by
    induction x, y using Quotient.inductionOn₂' with
    | _ X Y => exact congrArg (quotientMap ε hε) (map_add (extendFamilyHom c) X Y)
  map_mul' x y := by
    induction x, y using Quotient.inductionOn₂' with
    | _ X Y => exact congrArg (quotientMap ε hε) (map_mul (extendFamilyHom c) X Y)
  map_star' x := by
    induction x using Quotient.inductionOn' with
    | _ X => exact congrArg (quotientMap ε hε) (map_star (extendFamilyHom c) X)
  map_smul' q x := by
    induction x using Quotient.inductionOn' with
    | _ X =>
      change Quotient.map' (extendFamily c) _ (q • quotientMap ε hε X) =
        q • quotientMap ε hε (extendFamily c X)
      rw [← map_smul (quotientMap ε hε), ← map_smul (quotientMap ε hε)]
      exact congrArg (quotientMap ε hε) (map_smul (extendFamilyHom c) q X)

@[simp] theorem extendQuotient_mk (X : BoundedFamily (fun i => (c i).dim)) :
    extendQuotient c ε hε (quotientMap ε hε X) = quotientMap ε hε (extendFamily c X) := rfl

theorem extendQuotient_injective : Function.Injective (extendQuotient c ε hε) := by
  intro x y h
  induction x, y using Quotient.inductionOn₂' with
  | _ X Y =>
    change quotientMap ε hε (extendFamily c X) = quotientMap ε hε (extendFamily c Y) at h
    change quotientMap ε hε X = quotientMap ε hε Y
    exact (quotientMap_eq_iff ε hε X Y).mpr
      ((extendFamily_error_iff c ε X Y).mp ((quotientMap_eq_iff ε hε _ _).mp h))

theorem extendQuotient_one_eq_family :
    extendQuotient c ε hε 1 = quotientMap ε hε (extendFamily c 1) := rfl

theorem extendQuotient_one :
    extendQuotient c ε hε 1 = quotientProjection ε hε E (coordinate_projection c) := by
  rw [extendQuotient_one_eq_family, extendFamily_one, quotientProjection]

/-- The image includes every element supported on both sides by the corner projection. -/
theorem exists_preimage_of_supported (U : ErrorQuotient n ε hε)
    (hl : extendQuotient c ε hε 1 * U = U) (hr : U * extendQuotient c ε hε 1 = U) :
    ∃ V : ErrorQuotient (fun i => (c i).dim) ε hε, extendQuotient c ε hε V = U := by
  obtain ⟨X, rfl⟩ : ∃ X : BoundedFamily n, quotientMap ε hε X = U :=
    (errorCon n ε).mk'_surjective U
  refine ⟨quotientMap ε hε (compressFamily c X), ?_⟩
  rw [extendQuotient_mk, extendFamily_compressFamily, map_mul, map_mul,
    ← extendQuotient_one_eq_family, hl, hr]

end

end Networks.Dove
