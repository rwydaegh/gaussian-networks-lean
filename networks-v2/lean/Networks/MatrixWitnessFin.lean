import Networks.MatrixWitnessSplit
import Networks.MatrixGlobalSyntax
import Networks.MatrixRankRows
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The finite workspace on the matrix indices used by the ambient equation list. -/

noncomputable section

namespace Networks.MatrixWitness

open Networks.MatrixLowerClock Networks.MatrixClock Networks.MatrixProgram Matrix
open scoped Matrix Matrix.Norms.Frobenius

variable {α β γ α' β' γ' : Type*}

@[simp] theorem rect_reindex_transpose (e : α ≃ α') (f : β ≃ β') (A : Matrix α β ℝ) :
    (Matrix.reindex e f A)ᵀ = Matrix.reindex f e Aᵀ := rfl

theorem rect_reindex_mul [Fintype β] [Fintype β'] (e : α ≃ α') (f : β ≃ β') (g : γ ≃ γ')
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    Matrix.reindex e f A * Matrix.reindex f g B = Matrix.reindex e g (A * B) := by
  exact Matrix.submatrix_mul_equiv A B e.symm f.symm g.symm

theorem rect_reindex_blocks (e : α ≃ α') (A B C D : Matrix α α ℝ) :
    Matrix.reindex (e.sumCongr e) (e.sumCongr e) (fromBlocks A B C D) =
      fromBlocks (Matrix.reindex e e A) (Matrix.reindex e e B)
        (Matrix.reindex e e C) (Matrix.reindex e e D) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem trace_reindex [Fintype α] [Fintype α'] (e : α ≃ α') (A : Matrix α α ℝ) :
    (Matrix.reindex e e A).trace = A.trace :=
  e.symm.sum_comp (fun i => A i i)

theorem reindex_sqNorm [Fintype α] [Fintype α'] [DecidableEq α] [DecidableEq α']
    (e : α ≃ α') (A : Matrix α α ℝ) :
    ‖Matrix.reindex e e A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [Gram.frobenius_sq_eq_trace, Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, rect_reindex_transpose, rect_reindex_mul, trace_reindex]

variable {N d k : ℕ} {x : Fin d → ℕ → Bool} {a : ℕ → ℕ}
variable {size : Fin (N + 1) → ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]

abbrev dimension (size : Fin (N + 1) → ℕ) (Ω : Type) [Fintype Ω] :=
  Fintype.card (Space size Ω)

def ambientIndex : Space size Ω ≃ Fin (dimension size Ω) := Fintype.equivFin _

def packIndex : (Σ n : Fin (N + 1), Fin (size n) × Ω) ≃ Fin (dimension size Ω) :=
  (Equiv.sigmaProdDistrib (fun n => Fin (size n)) Ω).symm.trans ambientIndex

def packSquare :
    Matrix (Space size Ω) (Space size Ω) ℝ ≃⋆ₐ[ℝ] Mat (dimension size Ω) :=
  Matrix.reindexStarAlgEquiv ℝ ℝ ambientIndex

omit [DecidableEq Ω] in
theorem packSquare_transpose (A : Matrix (Space size Ω) (Space size Ω) ℝ) :
    (packSquare A)ᵀ = packSquare Aᵀ := rfl

omit [DecidableEq Ω] in
theorem packSquare_trace (A : Matrix (Space size Ω) (Space size Ω) ℝ) :
    (packSquare A).trace = A.trace := trace_reindex ambientIndex A

theorem packSquare_sqNorm (A : Matrix (Space size Ω) (Space size Ω) ℝ) :
    ‖packSquare A‖ ^ 2 = ‖A‖ ^ 2 := reindex_sqNorm ambientIndex A

theorem packSquare_projection (A : Matrix (Space size Ω) (Space size Ω) ℝ)
    (h : Capacity.Edge.IsProjection A) : Capacity.Edge.IsProjection (packSquare A) := by
  constructor
  · rw [packSquare_transpose, h.1]
  · rw [← map_mul, h.2]

omit [DecidableEq Ω] in
theorem ambient_dimension_eq (r : ClockRankPlan d k x a N)
    (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val) :
    dimension size Ω = r.ambient := by
  simp only [dimension, Space, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_mul, hm, r.ambient_eq, Fin.sum_univ_eq_sum_range]

variable {Q ι κ : Type}

def spatialRaw (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (L : Fixed.Var Q ι κ → Mat (dimension size Ω)) :
    MatrixGlobal.Assignment (dimension size Ω) Q ι κ
  | .root => packSquare (mask (fun i => i.1.1 = 0))
  | .seed => packSquare spatialSeed
  | .branch s => packSquare (spatialUnitary hs s)
  | .local v => L v

@[simp] theorem spatialRaw_clock (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (L : Fixed.Var Q ι κ → Mat (dimension size Ω)) :
    MatrixGlobal.clock.eval (spatialRaw hs L) = packSquare (diagonal spectralLabel) := by
  rw [MatrixGlobal.eval_clock, clockMatrix]
  simpa only [spatialRaw, ← map_one packSquare, ← map_sub, packSquare_transpose, ← map_mul,
    ← map_smul, ← map_add] using congrArg (packSquare (size := size) (Ω := Ω)) spatialSeed_clock

@[simp] theorem spatialRaw_branch (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (L : Fixed.Var Q ι κ → Mat (dimension size Ω)) (s : Fin 2) :
    (MatrixGlobal.branch s).eval (spatialRaw hs L) = packSquare (spatialBranch hs s) := by
  rw [MatrixGlobal.eval_branch, spatialBranch_eq]
  simp only [spatialRaw, map_mul, map_sub, map_one]

variable (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
variable (L : Fixed.Var Q ι κ → Mat (dimension size Ω))
variable (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind) (period : ℕ)

theorem spatialRaw_coverage :
    (MatrixGlobal.residual p types period .coverage).eval (spatialRaw hs L) =
      -packSquare (mask (fun i => i.1.1 = Fin.last N)) := by
  simp only [MatrixGlobal.residual, MatrixGlobal.eval_exprSub, Dove.Expr.eval, spatialRaw_branch,
    packSquare_transpose, Rat.cast_one, one_smul,
    ← map_one packSquare, ← map_mul, ← map_add, ← map_sub, ← map_neg]
  exact congrArg packSquare (spatialBranch_cover hs)

theorem coverage_sqNorm (r : ClockRankPlan d k x a N)
    (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val) :
    ‖(MatrixGlobal.residual p types period .coverage).eval (spatialRaw hs L)‖ ^ 2 = r.h := by
  rw [spatialRaw_coverage, norm_neg, packSquare_sqNorm, mask_sqNorm]
  change (Fintype.card {i : Space size Ω // atLevel (Fin.last N) i} : ℝ) = r.h
  rw [level_card, hm, Fin.val_last, r.level_eq N le_rfl, Nat.sub_self, pow_zero, mul_one]

theorem spatialRaw_branchUnitary (s : Fin 2) :
    (MatrixGlobal.residual p types period (.branchUnitary s)).eval (spatialRaw hs L) = 0 := by
  simp only [MatrixGlobal.residual, MatrixGlobal.eval_exprSub, MatrixGlobal.eval_exprSquare,
    Dove.Expr.eval, spatialRaw, Rat.cast_one, one_smul,
    packSquare_transpose, ← map_mul, spatialUnitary_gram, map_one, sub_self]

theorem spatialRaw_branchGram (s t : Fin 2) :
    (MatrixGlobal.residual p types period (.branchGram s t)).eval (spatialRaw hs L) = 0 := by
  simp only [MatrixGlobal.residual, MatrixGlobal.eval_exprSub, Dove.Expr.eval, spatialRaw_branch,
    packSquare_transpose, ← map_mul, spatialBranch_gram]
  by_cases he : s = t
  · rw [ite_eq_left he, ite_eq_left he, MatrixGlobal.eval_complement]
    simp only [spatialRaw, map_sub, map_one, sub_self]
  · simp [he, Dove.Expr.eval]

theorem spatialRaw_shift (s : Fin 2) :
    (MatrixGlobal.residual p types period (.shift s)).eval (spatialRaw hs L) = 0 := by
  simp only [MatrixGlobal.residual, MatrixGlobal.eval_exprSub, Dove.Expr.eval, spatialRaw_clock,
    spatialRaw_branch, ← map_mul, Rat.cast_ofNat, smul_mul_assoc, one_mul]
  rw [spatialBranch_shift, map_smul, sub_self]

end Networks.MatrixWitness
