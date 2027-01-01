import Networks.MatrixRankSyntax
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Read the ambient block Gram equations from the scalar-coordinate row list. -/

noncomputable section

namespace Networks.MatrixRank

open Networks.MatrixClock Networks.MatrixProgram Matrix
open Networks.Dove (Expr)
open scoped Matrix Matrix.Norms.Frobenius

variable {N d k : ℕ} {Q ι κ : Type}

abbrev DoubleMat (N : ℕ) := Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ

def blockIndex (s : Fin 2) (i : Fin N) : Fin N ⊕ Fin N := if s = 0 then Sum.inl i else Sum.inr i

def blockAt (A : DoubleMat N) (s t : Fin 2) : Mat N := A.submatrix (blockIndex s) (blockIndex t)

variable (pins : Pins d k ι) (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind)
  (period : ℕ) (x : Assignment N d k Q ι κ)

@[simp] theorem eval_global (r : MatrixGlobal.Row Q ι κ) :
    (residual pins p types period (.global r)).eval x =
      (MatrixGlobal.residual p types period r).eval (x ∘ Var.global) := eval_lift _ _

@[simp] theorem eval_fraction_local (j : Fin d) (r : Fin (k + 1)) :
    (residual pins p types period (.fractionLocal j r)).eval x =
      clockValue x * x (.fraction j r) - x (.fraction j r) * clockValue x := by
  simp [residual, clockValue, Dove.Expr.eval]

@[simp] theorem eval_split_local (j : Fin d) (r : Fin k) (s t : Fin 2) :
    (residual pins p types period (.splitLocal j r s t)).eval x =
      clockValue x * x (.split j r s t) - x (.split j r s t) * clockValue x := by
  simp [residual, clockValue, Dove.Expr.eval]

def pinValue (pins : Pins d k ι) (x : Assignment N d k Q ι κ) (pin : Pin d k) (t : Bool) : Mat N :=
  if t then ((pinExpr pins pin).eval x)ᵀ else (pinExpr pins pin).eval x

@[simp] theorem eval_pin_cross (pin : Pin d k) (s : Fin 2) (t : Bool) :
    (residual pins p types period (.pinCross pin s t)).eval x =
      pinValue pins x pin t * branchValue x s - branchValue x s * pinValue pins x pin t := by
  cases t <;> simp [residual, pinValue, branchValue, Dove.Expr.eval]

@[simp] theorem eval_split_source (j : Fin d) (r : Fin k) (s t : Fin 2) :
    (residual pins p types period (.splitSource j r s t)).eval x =
      blockAt ((splitMatrix x j r)ᴴ * splitMatrix x j r -
        fromBlocks (x (.fraction j r.castSucc)) 0 0 (x (.fraction j r.castSucc))) s t := by
  fin_cases s <;> fin_cases t <;> ext i l <;>
    simp [residual, blockAt, blockIndex, splitMatrix, Dove.Expr.eval,
      fromBlocks_transpose, fromBlocks_multiply]

@[simp] theorem eval_split_range (j : Fin d) (r : Fin k) (s t : Fin 2) :
    (residual pins p types period (.splitRange j r s t)).eval x =
      blockAt (splitMatrix x j r * (splitMatrix x j r)ᴴ -
        fromBlocks (targetValue pins x j r) 0 0 (x (.fraction j r.succ))) s t := by
  fin_cases s <;> fin_cases t <;> ext i l <;>
    simp [residual, blockAt, blockIndex, splitMatrix, Dove.Expr.eval, targetValue, targetExpr,
      fromBlocks_transpose, fromBlocks_multiply]

@[simp] theorem eval_carry (j : Fin d) :
    (residual pins p types period (.carry j)).eval x =
      x (.fraction j (Fin.last k)) - ambientClockRow x *
        fromBlocks (x (.fraction j 0)) 0 0 (x (.fraction j 0)) * (ambientClockRow x)ᴴ := by
  simp [residual, ambientClockRow, branchValue, Dove.Expr.eval,
    fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]

@[simp] theorem eval_root_source (j : Fin d) (s t : Fin 2) :
    (residual pins p types period (.rootSource j s t)).eval x =
      blockAt ((rootMatrix x j)ᴴ * rootMatrix x j -
        fromBlocks (x (.global .root) * x (.fraction j 0) * x (.global .root)) 0 0
          (x (.global .root) * x (.fraction j 0) * x (.global .root))) s t := by
  fin_cases s <;> fin_cases t <;> ext i l <;>
    simp [residual, rootMatrix, blockAt, blockIndex, Dove.Expr.eval,
      transpose_fromCols, fromRows_mul_fromCols]

@[simp] theorem eval_root_range (j : Fin d) :
    (residual pins p types period (.rootRange j)).eval x =
      rootMatrix x j * (rootMatrix x j)ᴴ - x (.reward j) := by
  simp [residual, rootMatrix, Dove.Expr.eval,
    transpose_fromCols, fromCols_mul_fromRows]

/-- Block identities satisfied even when the root source has to be clipped. -/
structure ExactRowsExceptRoot (pins : Pins d k ι) (x : Assignment N d k Q ι κ) : Prop where
  fraction_local : ∀ j r, clockValue x * x (.fraction j r) = x (.fraction j r) * clockValue x
  split_local : ∀ j r s t, clockValue x * x (.split j r s t) = x (.split j r s t) * clockValue x
  pin_cross : ∀ pin s t, pinValue pins x pin t * branchValue x s = branchValue x s * pinValue pins x pin t
  split_source : ∀ j r, (splitMatrix x j r)ᴴ * splitMatrix x j r =
    fromBlocks (x (.fraction j r.castSucc)) 0 0 (x (.fraction j r.castSucc))
  split_range : ∀ j r, splitMatrix x j r * (splitMatrix x j r)ᴴ =
    fromBlocks (targetValue pins x j r) 0 0 (x (.fraction j r.succ))
  carry : ∀ j, x (.fraction j (Fin.last k)) = ambientClockRow x *
    fromBlocks (x (.fraction j 0)) 0 0 (x (.fraction j 0)) * (ambientClockRow x)ᴴ
  root_range : ∀ j, rootMatrix x j * (rootMatrix x j)ᴴ = x (.reward j)

/-- Exact rank subsystem certificate in matrix block notation. -/
structure ExactRows (pins : Pins d k ι) (x : Assignment N d k Q ι κ) : Prop
    extends ExactRowsExceptRoot pins x where
  root_source : ∀ j, (rootMatrix x j)ᴴ * rootMatrix x j =
    fromBlocks (x (.global .root) * x (.fraction j 0) * x (.global .root)) 0 0
      (x (.global .root) * x (.fraction j 0) * x (.global .root))

@[simp] private theorem blockAt_zero (s t : Fin 2) : blockAt (0 : DoubleMat N) s t = 0 := by
  ext
  rfl

/-- The block certificate implies vanishing of every rank row. The inherited
clock/controller rows are supplied separately. -/
theorem rank_row_zero (h : ExactRows pins x)
    (hglobal : ∀ r, (MatrixGlobal.residual p types period r).eval (x ∘ Var.global) = 0)
    (r : Row d k Q ι κ) : (residual pins p types period r).eval x = 0 := by
  cases r <;> simp only [eval_global, eval_fraction_local, eval_split_local, eval_pin_cross,
    eval_split_source, eval_split_range, eval_carry, eval_root_source, eval_root_range, hglobal,
    h.fraction_local, h.split_local, h.pin_cross, h.split_source, h.split_range, h.carry,
    h.root_source, h.root_range, sub_self, blockAt_zero]

def Row.isRootSource : Row d k Q ι κ → Bool
  | .rootSource .. => true
  | _ => false

/-- All other rows are exact in a witness that clips the root source only. -/
theorem rank_row_zero_except_root (h : ExactRowsExceptRoot pins x)
    (hglobal : ∀ r, (MatrixGlobal.residual p types period r).eval (x ∘ Var.global) = 0)
    (r : Row d k Q ι κ) (hr : r.isRootSource = false) :
    (residual pins p types period r).eval x = 0 := by
  cases r <;> simp only [Row.isRootSource, Bool.true_eq_false] at hr <;>
    simp only [eval_global, eval_fraction_local, eval_split_local, eval_pin_cross,
      eval_split_source, eval_split_range, eval_carry, eval_root_range, hglobal,
      h.fraction_local, h.split_local, h.pin_cross, h.split_source, h.split_range, h.carry,
      h.root_range, sub_self, blockAt_zero]

end Networks.MatrixRank
