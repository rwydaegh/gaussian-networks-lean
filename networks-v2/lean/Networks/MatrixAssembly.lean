import Networks.DoveSyntax
import Networks.Gram
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Assemble independent matrix assignments on finite workspace levels. -/

namespace Networks.MatrixAssembly

open Matrix Dove
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius Kronecker
noncomputable section

section Expressions

variable {V : Type}

/-- Evaluate Dove syntax in a real star algebra, with matrix transpose as the real matrix star. -/
def eval {R : Type*} [Semiring R] [Algebra ℝ R] [Star R] (X : V → R) : Expr V → R
  | .var v => X v
  | .const q => (q : ℝ) • 1
  | .add p q => eval X p + eval X q
  | .mul p q => eval X p * eval X q
  | .adj p => star (eval X p)

theorem eval_fin {n : ℕ} (X : V → Mat n) (p : Expr V) :
    eval X p = p.eval X := by
  induction p <;> simp only [eval, Expr.eval, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, *]

theorem eval_map {R T : Type*} [Semiring R] [Algebra ℝ R] [Star R]
    [Semiring T] [Algebra ℝ T] [Star T] (f : R →⋆ₐ[ℝ] T) (X : V → R) (p : Expr V) :
    eval (fun v => f (X v)) p = f (eval X p) := by
  induction p <;> simp only [eval, map_one, map_smul, map_add, map_mul, map_star, *]

private theorem eval_pi {I : Type*} {R : I → Type*}
    [∀ i, Semiring (R i)] [∀ i, Algebra ℝ (R i)] [∀ i, Star (R i)]
    (X : ∀ i, V → R i) (p : Expr V) (i : I) :
    eval (fun v i => X i v) p i = eval (X i) p := by
  induction p <;> simp only [eval, Pi.one_apply, Pi.smul_apply, Pi.add_apply, Pi.mul_apply,
    Pi.star_apply, *]

end Expressions

section Reindex

variable {I : Type*} {K : I → Type*} {E : Type*}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [Fintype E] [DecidableEq E]

private def blocks : (∀ i, Matrix (K i) (K i) ℝ) →⋆ₐ[ℝ] Matrix (Σ i, K i) (Σ i, K i) ℝ where
  __ := blockDiagonal'RingHom K ℝ
  commutes' r := by
    change blockDiagonal' (algebraMap ℝ (∀ i, Matrix (K i) (K i) ℝ) r) = _
    simp only [Algebra.algebraMap_eq_smul_one, blockDiagonal'_smul, blockDiagonal'_one]
  map_star' A := (blockDiagonal'_conjTranspose A).symm

/-- The block diagonal assembly in any equivalent ambient coordinate type. -/
def assemble (e : (Σ i, K i) ≃ E) :
    (∀ i, Matrix (K i) (K i) ℝ) →⋆ₐ[ℝ] Matrix E E ℝ :=
  (Matrix.reindexStarAlgEquiv ℝ ℝ e).toStarAlgHom.comp blocks

variable (e : (Σ i, K i) ≃ E)

theorem assemble_apply (A : ∀ i, Matrix (K i) (K i) ℝ) (u v : (Σ i, K i)) :
    assemble e A (e u) (e v) = blockDiagonal' A u v := by
  change blockDiagonal' A (e.symm (e u)) (e.symm (e v)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

theorem assemble_apply_same (A : ∀ i, Matrix (K i) (K i) ℝ) (i : I) (u v : K i) :
    assemble e A (e ⟨i, u⟩) (e ⟨i, v⟩) = A i u v := by
  rw [assemble_apply, blockDiagonal'_apply_eq]

theorem assemble_apply_ne (A : ∀ i, Matrix (K i) (K i) ℝ) {i j : I} (h : i ≠ j)
    (u : K i) (v : K j) : assemble e A (e ⟨i, u⟩) (e ⟨j, v⟩) = 0 := by
  rw [assemble_apply, blockDiagonal'_apply_ne A _ _ h]

theorem eval_assemble {V : Type} (X : ∀ i, V → Matrix (K i) (K i) ℝ) (p : Expr V) :
    eval (fun v => assemble e (fun i => X i v)) p = assemble e (fun i => eval (X i) p) := by
  rw [eval_map]
  exact congrArg (assemble e) (funext (eval_pi X p))

theorem eval_assemble_fin {n : ℕ} (e : (Σ i, K i) ≃ Fin n) {V : Type}
    (X : ∀ i, V → Matrix (K i) (K i) ℝ) (p : Expr V) :
    p.eval (fun v => assemble e (fun i => X i v)) = assemble e (fun i => eval (X i) p) := by
  rw [← eval_fin, eval_assemble]

theorem assemble_transpose (A : ∀ i, Matrix (K i) (K i) ℝ) :
    (assemble e A)ᵀ = assemble e (fun i => (A i)ᵀ) := by
  have h : star A = fun i => (A i)ᵀ := by
    funext i
    rw [Pi.star_apply, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [← h]
  simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (map_star (assemble e) A).symm

theorem assemble_trace (A : ∀ i, Matrix (K i) (K i) ℝ) :
    (assemble e A).trace = ∑ i, (A i).trace := by
  let f (i : Σ i, K i) : ℝ := blockDiagonal' A i i
  change (∑ i, f (e.symm i)) = _
  rw [Equiv.sum_comp, Fintype.sum_sigma]
  simp only [f, blockDiagonal'_apply_eq, trace, diag_apply]

theorem assemble_frobenius_sq (A : ∀ i, Matrix (K i) (K i) ℝ) :
    ‖assemble e A‖ ^ 2 = ∑ i, ‖A i‖ ^ 2 := by
  rw [Gram.frobenius_sq_eq_trace, ← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul,
    assemble_trace]
  simp only [Pi.mul_apply, Pi.star_apply, Matrix.star_eq_conjTranspose,
    Gram.frobenius_sq_eq_trace]

theorem assemble_posSemidef (A : ∀ i, Matrix (K i) (K i) ℝ)
    (hA : ∀ i, (A i).PosSemidef) : (assemble e A).PosSemidef := by
  let B (i : I) := CFC.sqrt (A i)
  have hB : star B * B = A := by
    funext i
    change star (CFC.sqrt (A i)) * CFC.sqrt (A i) = A i
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (A i))).star_eq,
      CFC.sqrt_mul_sqrt_self _ (hA i).nonneg]
  rw [← hB, map_mul, map_star, Matrix.star_eq_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

theorem assemble_projection (A : ∀ i, Matrix (K i) (K i) ℝ)
    (hA : ∀ i, Capacity.Edge.IsProjection (A i)) : Capacity.Edge.IsProjection (assemble e A) := by
  refine ⟨(assemble_transpose e A).trans (congrArg (assemble e) (funext fun i => (hA i).1)), ?_⟩
  rw [← map_mul]
  exact congrArg (assemble e) (funext fun i => (hA i).2)

theorem assemble_contraction (A : ∀ i, Matrix (K i) (K i) ℝ)
    (hA : ∀ i, (1 - (A i)ᵀ * A i).PosSemidef) :
    (1 - (assemble e A)ᵀ * assemble e A).PosSemidef := by
  have h := assemble_posSemidef e (1 - (fun i => (A i)ᵀ) * A) hA
  simpa only [map_sub, map_one, map_mul, ← assemble_transpose] using h

/-- A scalar clock on each level is diagonal in the ambient basis. -/
theorem assemble_smul_one (a : I → ℝ) :
    assemble e (fun i => a i • (1 : Matrix (K i) (K i) ℝ)) =
      diagonal (fun x => a (e.symm x).1) := by
  have h : (fun i => a i • (1 : Matrix (K i) (K i) ℝ)) =
      (fun i => diagonal (fun _ : K i => a i)) := by
    funext i
    rw [← diagonal_one, ← diagonal_smul]
    congr 1
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  change (blockDiagonal' (fun i => a i • (1 : Matrix (K i) (K i) ℝ))).submatrix
    e.symm e.symm = _
  rw [h, blockDiagonal'_diagonal, submatrix_diagonal_equiv]
  rfl

/-- Every assembled operator commutes with the clock that is scalar on its blocks. -/
theorem commute_level (a : I → ℝ) (A : ∀ i, Matrix (K i) (K i) ℝ) :
    Commute (diagonal (fun x => a (e.symm x).1)) (assemble e A) := by
  rw [← assemble_smul_one e a]
  change assemble e _ * assemble e _ = assemble e _ * assemble e _
  rw [← map_mul, ← map_mul]
  apply congrArg (assemble e)
  funext i
  simp only [Pi.mul_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]


/-- Reindexing each local matrix before assembly amounts to composing the ambient equivalence. -/
theorem assemble_reindex_blocks {L : I → Type*} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (r : ∀ i, L i ≃ K i) (A : ∀ i, Matrix (L i) (L i) ℝ) :
    assemble e (fun i => reindex (r i) (r i) (A i)) =
      assemble ((Equiv.sigmaCongrRight r).trans e) A := by
  let f := (Equiv.sigmaCongrRight r).trans e
  apply Matrix.ext
  intro u v
  obtain ⟨⟨i, x⟩, rfl⟩ := f.surjective u
  obtain ⟨⟨j, y⟩, rfl⟩ := f.surjective v
  change assemble e _ (e ⟨i, r i x⟩) (e ⟨j, r j y⟩) =
    assemble f A (f ⟨i, x⟩) (f ⟨j, y⟩)
  by_cases h : i = j
  · subst j
    rw [assemble_apply_same, assemble_apply_same]
    change A i ((r i).symm (r i x)) ((r i).symm (r i y)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rw [assemble_apply_ne e _ h, assemble_apply_ne f _ h]

end Reindex

section Product

variable {I : Type*} [Fintype I] [DecidableEq I]
  (K : I → Type*) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  (Ω : Type*) [Fintype Ω] [DecidableEq Ω]

/-- Assembly on workspace levels that all share an independent bit coordinate. -/
def product :
    (∀ i, Matrix (K i × Ω) (K i × Ω) ℝ) →⋆ₐ[ℝ]
      Matrix ((Σ i, K i) × Ω) ((Σ i, K i) × Ω) ℝ :=
  assemble (Equiv.sigmaProdDistrib K Ω).symm

theorem product_one_kronecker (B : Matrix Ω Ω ℝ) :
    product K Ω (fun i => (1 : Matrix (K i) (K i) ℝ) ⊗ₖ B) =
      (1 : Matrix (Σ i, K i) (Σ i, K i) ℝ) ⊗ₖ B := by
  ext ⟨⟨i, u⟩, a⟩ ⟨⟨j, v⟩, b⟩
  rw [kronecker_apply]
  by_cases h : i = j
  · subst j
    rw [show product K Ω (fun i => (1 : Matrix (K i) (K i) ℝ) ⊗ₖ B)
      (⟨i, u⟩, a) (⟨i, v⟩, b) = ((1 : Matrix (K i) (K i) ℝ) ⊗ₖ B) (u, a) (v, b)
      from assemble_apply_same (Equiv.sigmaProdDistrib K Ω).symm _ i (u, a) (v, b)]
    rw [kronecker_apply]
    simp only [Matrix.one_apply, Sigma.mk.injEq, true_and, heq_eq_eq]
  · rw [show product K Ω (fun i => (1 : Matrix (K i) (K i) ℝ) ⊗ₖ B)
      (⟨i, u⟩, a) (⟨j, v⟩, b) = 0
      from assemble_apply_ne (Equiv.sigmaProdDistrib K Ω).symm _ h (u, a) (v, b)]
    have hj : (⟨i, u⟩ : Sigma K) ≠ ⟨j, v⟩ := fun hv => h (congrArg Sigma.fst hv)
    simp [hj]

/-- Passing to a final ambient basis leaves the identity tensor factor unchanged up to reindexing. -/
theorem reindex_product_one_kronecker {E : Type*} [Fintype E] [DecidableEq E]
    (e : ((Σ i, K i) × Ω) ≃ E) (B : Matrix Ω Ω ℝ) :
    assemble ((Equiv.sigmaProdDistrib K Ω).symm.trans e)
      (fun i => (1 : Matrix (K i) (K i) ℝ) ⊗ₖ B) =
      reindex e e ((1 : Matrix (Σ i, K i) (Σ i, K i) ℝ) ⊗ₖ B) := by
  change reindex e e (product K Ω (fun i => (1 : Matrix (K i) (K i) ℝ) ⊗ₖ B)) = _
  rw [product_one_kronecker]

/-- The diagonal clock on workspace levels commutes with the assembled assignments. -/
theorem product_commute_level (a : I → ℝ)
    (A : ∀ i, Matrix (K i × Ω) (K i × Ω) ℝ) :
    Commute (diagonal (fun x : (Σ i, K i) × Ω => a x.1.1)) (product K Ω A) :=
  commute_level (Equiv.sigmaProdDistrib K Ω).symm a A

end Product

#print axioms eval_assemble_fin
#print axioms assemble_contraction
#print axioms commute_level
#print axioms product_one_kronecker

end

end Networks.MatrixAssembly
