import Capacity.Edges
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.RingTheory.Congruence.Basic

/-! Dimension-independent Frobenius errors form a congruence on operator-bounded families. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
open WithLp

namespace Networks.Dove

/-- A square real matrix in dimension `d`. -/
abbrev SquareMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The Euclidean operator norm, used for the uniform bound on representatives. -/
def opNorm {d : ℕ} (A : SquareMatrix d) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A‖

theorem opNorm_nonneg {d : ℕ} (A : SquareMatrix d) : 0 ≤ opNorm A := norm_nonneg _

@[simp] theorem opNorm_star {d : ℕ} (A : SquareMatrix d) :
    opNorm (star A) = opNorm A :=
  Matrix.l2_opNorm_conjTranspose A

theorem opNorm_one_le {d : ℕ} : opNorm (1 : SquareMatrix d) ≤ 1 := by
  unfold opNorm
  rw [map_one]
  exact ContinuousLinearMap.norm_id_le

/-- An orthogonal projection is contractive, including in dimension zero. -/
theorem projection_opNorm_le {d : ℕ} {A : SquareMatrix d}
    (hA : Capacity.Edge.IsProjection A) : opNorm A ≤ 1 := by
  have hs : Aᴴ = A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.1
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hs, hA.2] at h
  change opNorm A = opNorm A * opNorm A at h
  nlinarith [opNorm_nonneg A]

private theorem frobenius_norm_sq_cols {d : ℕ} (A : SquareMatrix d) :
    ‖A‖ ^ 2 = ∑ j : Fin d, ‖toLp 2 (fun i : Fin d => A i j)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_comm

/-- Recover the unnormalized Frobenius square from the trace per coordinate. -/
theorem frobenius_norm_sq_eq_dim_mul_sqNorm {d : ℕ} (A : SquareMatrix d) :
    ‖A‖ ^ 2 = (d : ℝ) * Capacity.Edge.sqNorm A := by
  have ht : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_comm]
    simp only [pow_two]
  by_cases hd : d = 0
  · subst d
    have hA : A = 0 := by
      ext i
      exact Fin.elim0 i
    simp [hA]
  · have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    rw [ht, Capacity.Edge.sqNorm, Capacity.Edge.tau, Fintype.card_fin,
      mul_div_cancel₀ _ hd']

/-- A bound on the normalized error gives a Frobenius bound at scale `√d`. -/
theorem frobenius_norm_le_scaled_of_sqNorm_le {d : ℕ} {A : SquareMatrix d} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : Capacity.Edge.sqNorm A ≤ δ) :
    ‖A‖ ≤ Real.sqrt d * Real.sqrt δ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [frobenius_norm_sq_eq_dim_mul_sqNorm, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hδ]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- Return from a scaled Frobenius estimate to the normalized squared error. -/
theorem sqNorm_le_of_frobenius_norm_le_scaled {d : ℕ} {A : SquareMatrix d} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (h : ‖A‖ ≤ C * (Real.sqrt d * Real.sqrt δ)) :
    Capacity.Edge.sqNorm A ≤ C ^ 2 * δ := by
  by_cases hd : d = 0
  · subst d
    simp [Capacity.Edge.sqNorm, Capacity.Edge.tau, mul_nonneg (sq_nonneg C) hδ]
  · have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hs := (sq_le_sq₀ (norm_nonneg A)
      (mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).mpr h
    rw [frobenius_norm_sq_eq_dim_mul_sqNorm, mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hδ] at hs
    have ht : (d : ℝ) * Capacity.Edge.sqNorm A ≤ (d : ℝ) * (C ^ 2 * δ) := by
      calc
        _ ≤ C ^ 2 * ((d : ℝ) * δ) := hs
        _ = _ := by ring
    by_contra! hb
    exact (mul_lt_mul_of_pos_left hb hd').not_ge ht

/-- Left multiplication by a bounded operator controls the Frobenius error. -/
theorem frobenius_mul_le_op {d : ℕ} (A B : SquareMatrix d) :
    ‖A * B‖ ≤ opNorm A * ‖B‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (opNorm_nonneg _) (norm_nonneg _))).mp
  rw [frobenius_norm_sq_cols (A * B), mul_pow, frobenius_norm_sq_cols B, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hcol : toLp 2 (fun i : Fin d => (A * B) i j) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A (toLp 2 (fun i : Fin d => B i j)) := by
    rw [Matrix.toEuclideanCLM_toLp]
    rfl
  rw [hcol, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (opNorm_nonneg _) (norm_nonneg _))).mpr
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A).le_opNorm _)

/-- Right multiplication by a bounded operator controls the Frobenius error. -/
theorem frobenius_mul_le_op_right {d : ℕ} (A B : SquareMatrix d) :
    ‖A * B‖ ≤ ‖A‖ * opNorm B := by
  have h := frobenius_mul_le_op (star B) (star A)
  rw [← star_mul, norm_star, opNorm_star, norm_star, mul_comm] at h
  exact h

variable {I : Type*}

/-- Dimensions are allowed to vary across the family. -/
abbrev MatrixFamily (n : I → ℕ) := ∀ i, SquareMatrix (n i)

/-- The ring of families uniformly bounded in Euclidean operator norm. -/
def boundedSubalgebra (n : I → ℕ) : StarSubalgebra ℚ (MatrixFamily n) where
  carrier := {A | ∃ C : ℝ, 0 ≤ C ∧ ∀ i, opNorm (A i) ≤ C}
  zero_mem' := by
    refine ⟨0, le_rfl, fun i => ?_⟩
    change opNorm (0 : SquareMatrix (n i)) ≤ 0
    simp [opNorm]
  one_mem' := ⟨1, zero_le_one, fun _ => opNorm_one_le⟩
  add_mem' {A B} := by
    rintro ⟨C, hC, hA⟩ ⟨D, hD, hB⟩
    refine ⟨C + D, add_nonneg hC hD, fun i => ?_⟩
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n i)) (A i + B i)‖ ≤ C + D
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hA i) (hB i))
  mul_mem' {A B} := by
    rintro ⟨C, hC, hA⟩ ⟨D, hD, hB⟩
    refine ⟨C * D, mul_nonneg hC hD, fun i => ?_⟩
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n i)) (A i * B i)‖ ≤ C * D
    rw [map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (hA i) (hB i) (opNorm_nonneg _) hC)
  algebraMap_mem' q := by
    refine ⟨‖(q : ℝ)‖, norm_nonneg _, fun i => ?_⟩
    rw [Pi.algebraMap_apply]
    have h : algebraMap ℚ (SquareMatrix (n i)) q =
        (q : ℝ) • (1 : SquareMatrix (n i)) := by
      ext a b
      by_cases hab : a = b <;>
        simp [Matrix.algebraMap_matrix_apply, hab]
    rw [h]
    change opNorm ((q : ℝ) • (1 : SquareMatrix (n i))) ≤ _
    unfold opNorm
    rw [map_smul, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) opNorm_one_le
  star_mem' {A} := by
    rintro ⟨C, hC, hA⟩
    refine ⟨C, hC, fun i => ?_⟩
    change opNorm (star (A i)) ≤ C
    simpa only [opNorm_star] using hA i

abbrev BoundedFamily (n : I → ℕ) := ↥(boundedSubalgebra n)

/-- Construct a bounded family from an arbitrary uniform operator bound. -/
def boundedMk {n : I → ℕ} (A : MatrixFamily n)
    (hA : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, opNorm (A i) ≤ C) : BoundedFamily n :=
  ⟨A, hA⟩

/-- The pointwise representative of a bounded family. -/
def BoundedFamily.atIndex {n : I → ℕ} (A : BoundedFamily n) (i : I) :
    SquareMatrix (n i) :=
  A.val i

@[simp] theorem boundedMk_atIndex {n : I → ℕ} (A : MatrixFamily n) (hA) (i : I) :
    (boundedMk A hA).atIndex i = A i := rfl

/-- Evaluate a bounded family at one index, preserving all star algebra operations. -/
def familyEval {n : I → ℕ} (i : I) : BoundedFamily n →⋆ₐ[ℚ] SquareMatrix (n i) where
  toFun A := A.atIndex i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp] theorem familyEval_apply {n : I → ℕ} (i : I) (A : BoundedFamily n) :
    familyEval i A = A.atIndex i := rfl

/-- The uniform big-O relation for a given nonnegative Frobenius error scale. -/
def UniformError {n : I → ℕ} (ε : I → ℝ) (A B : BoundedFamily n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖A.atIndex i - B.atIndex i‖ ≤ C * ε i

variable {n : I → ℕ}

private theorem uniformError_refl (ε : I → ℝ) (A : BoundedFamily n) :
    UniformError ε A A :=
  ⟨0, le_rfl, fun i => by simp⟩

private theorem uniformError_symm {ε : I → ℝ} {A B : BoundedFamily n}
    (h : UniformError ε A B) : UniformError ε B A := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun i => (norm_sub_rev _ _).le.trans (h i)⟩

private theorem uniformError_trans {ε : I → ℝ} {A B D : BoundedFamily n}
    (h : UniformError ε A B) (k : UniformError ε B D) : UniformError ε A D := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨E, hE, k⟩ := k
  refine ⟨C + E, add_nonneg hC hE, fun i => ?_⟩
  have ht := norm_add_le (A.atIndex i - B.atIndex i) (B.atIndex i - D.atIndex i)
  rw [sub_add_sub_cancel] at ht
  rw [add_mul]
  exact ht.trans (add_le_add (h i) (k i))

private theorem uniformError_add {ε : I → ℝ} {A B D E : BoundedFamily n}
    (h : UniformError ε A B) (k : UniformError ε D E) :
    UniformError ε (A + D) (B + E) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨F, hF, k⟩ := k
  refine ⟨C + F, add_nonneg hC hF, fun i => ?_⟩
  change ‖A.atIndex i + D.atIndex i - (B.atIndex i + E.atIndex i)‖ ≤ _
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h i) (k i))

private theorem uniformError_mul {ε : I → ℝ} {A B D E : BoundedFamily n}
    (h : UniformError ε A B) (k : UniformError ε D E) :
    UniformError ε (A * D) (B * E) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨F, hF, k⟩ := k
  obtain ⟨L, hL, hA⟩ := A.property
  obtain ⟨R, hR, hE⟩ := E.property
  refine ⟨L * F + C * R, add_nonneg (mul_nonneg hL hF) (mul_nonneg hC hR), fun i => ?_⟩
  change ‖A.atIndex i * D.atIndex i - B.atIndex i * E.atIndex i‖ ≤ _
  have ht : A.atIndex i * D.atIndex i - B.atIndex i * E.atIndex i =
      A.atIndex i * (D.atIndex i - E.atIndex i) +
        (A.atIndex i - B.atIndex i) * E.atIndex i := by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]
  rw [ht]
  calc
    _ ≤ ‖A.atIndex i * (D.atIndex i - E.atIndex i)‖ +
        ‖(A.atIndex i - B.atIndex i) * E.atIndex i‖ := norm_add_le _ _
    _ ≤ opNorm (A.atIndex i) * ‖D.atIndex i - E.atIndex i‖ +
        ‖A.atIndex i - B.atIndex i‖ * opNorm (E.atIndex i) :=
      add_le_add (frobenius_mul_le_op _ _) (frobenius_mul_le_op_right _ _)
    _ ≤ L * (F * ε i) + (C * ε i) * R :=
      add_le_add (mul_le_mul (hA i) (k i) (norm_nonneg _) hL)
        (mul_le_mul (h i) (hE i) (opNorm_nonneg _) ((norm_nonneg _).trans (h i)))
    _ = (L * F + C * R) * ε i := by ring

private theorem uniformError_star {ε : I → ℝ} {A B : BoundedFamily n}
    (h : UniformError ε A B) : UniformError ε (star A) (star B) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun i => ?_⟩
  change ‖star (A.atIndex i) - star (B.atIndex i)‖ ≤ _
  rw [← star_sub, norm_star]
  exact h i

/-- The ring congruence of differences uniformly controlled by `ε`. -/
def errorCon (n : I → ℕ) (ε : I → ℝ) : RingCon (BoundedFamily n) where
  r := UniformError ε
  iseqv := ⟨uniformError_refl ε, uniformError_symm, uniformError_trans⟩
  add' := uniformError_add
  mul' := uniformError_mul

/-- Quotient of bounded matrix families by uniform errors at scale `ε`. -/
abbrev ErrorQuotient (n : I → ℕ) (ε : I → ℝ) (_hε : ∀ i, 0 ≤ ε i) :=
  (errorCon n ε).Quotient

variable (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)

instance : StarRing (errorCon n ε).Quotient where
  star := Quotient.map' star (fun _ _ h => uniformError_star h)
  star_involutive := by
    intro x
    induction x using Quotient.inductionOn' with
    | _ A => exact congrArg (errorCon n ε).mk' (star_star A)
  star_mul x y := by
    induction x, y using Quotient.inductionOn₂' with
    | _ A B => exact congrArg (errorCon n ε).mk' (star_mul A B)
  star_add x y := by
    induction x, y using Quotient.inductionOn₂' with
    | _ A B => exact congrArg (errorCon n ε).mk' (star_add A B)

/-- The quotient map as a rational star algebra homomorphism. -/
def quotientMap : BoundedFamily n →⋆ₐ[ℚ] ErrorQuotient n ε hε where
  toAlgHom := (errorCon n ε).mkₐ (α := ℚ)
  map_star' _ := rfl

/-- The quotient map identifies exactly the pairs with a uniform Frobenius error bound. -/
theorem quotientMap_eq_iff (A B : BoundedFamily n) :
    quotientMap ε hε A = quotientMap ε hε B ↔ UniformError ε A B :=
  (errorCon n ε).eq

/-- A pointwise projection family is uniformly operator bounded by one. -/
def boundedProjection (A : MatrixFamily n)
    (hA : ∀ i, Capacity.Edge.IsProjection (A i)) : BoundedFamily n :=
  boundedMk A ⟨1, zero_le_one, fun i => projection_opNorm_le (hA i)⟩

@[simp] theorem boundedProjection_atIndex (A : MatrixFamily n) (hA) (i : I) :
    (boundedProjection A hA).atIndex i = A i := rfl

/-- A bounded pointwise projection is self-adjoint. -/
theorem boundedProjection_star (A : MatrixFamily n)
    (hA : ∀ i, Capacity.Edge.IsProjection (A i)) :
    star (boundedProjection A hA) = boundedProjection A hA := by
  apply Subtype.ext
  funext i
  change (A i)ᴴ = A i
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (hA i).1]

/-- A bounded pointwise projection is idempotent. -/
theorem boundedProjection_mul_self (A : MatrixFamily n)
    (hA : ∀ i, Capacity.Edge.IsProjection (A i)) :
    boundedProjection A hA * boundedProjection A hA = boundedProjection A hA := by
  apply Subtype.ext
  funext i
  exact (hA i).2

/-- Project a uniformly bounded family to its error class. -/
def project (A : MatrixFamily n) (hA : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, opNorm (A i) ≤ C) :
    ErrorQuotient n ε hε :=
  quotientMap ε hε (boundedMk A hA)

theorem project_eq_iff (A B : MatrixFamily n) (hA) (hB) :
    project ε hε A hA = project ε hε B hB ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖A i - B i‖ ≤ C * ε i :=
  quotientMap_eq_iff ε hε _ _

/-- The error class of a family of orthogonal projections. -/
def quotientProjection (A : MatrixFamily n) (hA : ∀ i, Capacity.Edge.IsProjection (A i)) :
    ErrorQuotient n ε hε :=
  quotientMap ε hε (boundedProjection A hA)

@[simp] theorem quotientProjection_star
    (A : MatrixFamily n) (hA : ∀ i, Capacity.Edge.IsProjection (A i)) :
    star (quotientProjection ε hε A hA) = quotientProjection ε hε A hA := by
  rw [quotientProjection, ← map_star, boundedProjection_star]

@[simp] theorem quotientProjection_mul_self
    (A : MatrixFamily n) (hA : ∀ i, Capacity.Edge.IsProjection (A i)) :
    quotientProjection ε hε A hA * quotientProjection ε hε A hA =
      quotientProjection ε hε A hA := by
  rw [quotientProjection, ← map_mul, boundedProjection_mul_self]

#print axioms quotientMap_eq_iff
#print axioms quotientProjection_mul_self
#print axioms frobenius_norm_le_scaled_of_sqNorm_le
#print axioms sqNorm_le_of_frobenius_norm_le_scaled

end Networks.Dove
