import Networks.MatrixFixed
import Networks.MatrixClockBoth

/-! Fixed ambient polynomial rows for the spectral clock and its controller. -/

noncomputable section

namespace Networks.MatrixGlobal

open Networks.MatrixClock Networks.MatrixProgram
open Networks.Dove (Expr Kind)
open scoped Matrix Matrix.Norms.Frobenius
open Matrix

variable {N : ℕ} {Q ι κ : Type}

/-- The domain of a letter which can occur in an emitted polynomial. -/
inductive LetterKind where
  | projection | contraction | unitary
  deriving DecidableEq

inductive Var (Q ι κ : Type) where
  | root | seed
  | branch (s : Fin 2)
  | local (v : Fixed.Var Q ι κ)
  deriving Fintype

inductive Row (Q ι κ : Type) where
  | branchUnitary (s : Fin 2)
  | branchGram (s t : Fin 2)
  | coverage
  | shift (s : Fin 2)
  | locality (v : Fixed.Var Q ι κ)
  | controllerUnitary
  | letterUnitary (l : ι)
  | controller (r : Fixed.Row Q ι κ)
  deriving Fintype

abbrev E (Q ι κ : Type) := Expr (Var Q ι κ)

abbrev Assignment (N : ℕ) (Q ι κ : Type) := Var Q ι κ → Mat N

open Networks.Dove.Expr (var const add mul adj)

def exprSub {α : Type} (x y : Expr α) : Expr α := add x (mul (const (-1)) y)

def exprComm {α : Type} (x y : Expr α) : Expr α := exprSub (mul x y) (mul y x)

def exprSquare {α : Type} (x : Expr α) : Expr α := mul (adj x) x

def replace {α β : Type} (f : α → Expr β) : Expr α → Expr β
  | .var i => f i
  | .const a => .const a
  | .add x y => .add (replace f x) (replace f y)
  | .mul x y => .mul (replace f x) (replace f y)
  | .adj x => .adj (replace f x)

@[simp] theorem eval_replace {α β : Type} (x : β → Mat N) (f : α → Expr β) (e : Expr α) :
    (replace f e).eval x = e.eval (fun j => (f j).eval x) := by
  induction e <;> simp [replace, Dove.Expr.eval, *]

@[simp] theorem eval_exprSub {α : Type} (x : α → Mat N) (u v : Expr α) :
    (exprSub u v).eval x = u.eval x - v.eval x := by
  simp [exprSub, Dove.Expr.eval, sub_eq_add_neg]

@[simp] theorem eval_exprComm {α : Type} (x : α → Mat N) (u v : Expr α) :
    (exprComm u v).eval x = u.eval x * v.eval x - v.eval x * u.eval x := by
  simp [exprComm, Dove.Expr.eval]

@[simp] theorem eval_exprSquare {α : Type} (x : α → Mat N) (u : Expr α) :
    (exprSquare u).eval x = (u.eval x)ᵀ * u.eval x := rfl

def complement : E Q ι κ := exprSub (const 1) (var .root)

def clock : E Q ι κ :=
  add (var .root) (mul (const (1 / 2))
    (mul (mul complement (exprSquare (var .seed))) complement))

def branch (s : Fin 2) : E Q ι κ := mul (var (.branch s)) complement

/-- Materialize the local increment as the rational multiple of the spectral
clock. Positive registers are products of a contraction with its adjoint. -/
def localExpr (period : ℕ) : Fixed.Var Q ι κ → E Q ι κ
  | .inc => mul (const ((period : ℚ)⁻¹)) clock
  | .K => exprSquare (var (.local .K))
  | .C i => exprSquare (var (.local (.C i)))
  | .B i => exprSquare (var (.local (.B i)))
  | v => var (.local v)

def rawKind (types : ι → LetterKind) : Var Q ι κ → Kind
  | .root | .local (.H) | .local (.P _) | .local (.F _) => .proj
  | .local (.X l) => if types l = .projection then .proj else .contr
  | _ => .contr

def residual (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ) : Row Q ι κ → E Q ι κ
  | .branchUnitary s => exprSub (exprSquare (var (.branch s))) (const 1)
  | .branchGram s t => exprSub (mul (adj (branch s)) (branch t))
      (if s = t then complement else const 0)
  | .coverage => exprSub (add (mul (branch 0) (adj (branch 0)))
      (mul (branch 1) (adj (branch 1)))) (const 1)
  | .shift s => exprSub (mul clock (branch s)) (mul (const 2) (mul (branch s) clock))
  | .locality v => exprComm clock (localExpr period v)
  | .controllerUnitary => exprSub (exprSquare (var (.local .U))) (const 1)
  | .letterUnitary l => if types l = .unitary then
      exprSub (exprSquare (var (.local (.X l)))) (const 1) else const 0
  | .controller r => replace (localExpr period) (p.residual r)

/-- The controller is a finite subsystem. Its root can be used as the named
projection when the subsystem is treated as a standalone Dove system. -/
def system (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ) :
    Dove.System (Var Q ι κ) (Row Q ι κ) where
  kind := rawKind types
  residual := residual p types period
  reward := .root
  reward_proj := rfl

def localAssignment (period : ℕ) (x : Assignment N Q ι κ) : Fixed.Var Q ι κ → Mat N :=
  fun v => (localExpr period v).eval x

@[simp] theorem eval_complement (x : Assignment N Q ι κ) : complement.eval x = 1 - x .root := by
  simp [complement, Dove.Expr.eval]

@[simp] theorem eval_clock (x : Assignment N Q ι κ) : clock.eval x =
    clockMatrix (x .root) ((x .seed)ᵀ * x .seed) := by
  simp [clock, Dove.Expr.eval, clockMatrix]

@[simp] theorem eval_branch (x : Assignment N Q ι κ) (s : Fin 2) :
    (branch s).eval x = x (.branch s) * (1 - x .root) := by
  simp [branch, Dove.Expr.eval]

@[simp] theorem eval_controller (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ)
    (x : Assignment N Q ι κ) (r : Fixed.Row Q ι κ) :
    (residual p types period (.controller r)).eval x = (p.residual r).eval (localAssignment period x) :=
  eval_replace x (localExpr period) (p.residual r)

@[simp] theorem eval_locality (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ)
    (x : Assignment N Q ι κ) (v : Fixed.Var Q ι κ) :
    (residual p types period (.locality v)).eval x =
      clock.eval x * localAssignment period x v - localAssignment period x v * clock.eval x := by
  simp only [residual, eval_exprComm, localAssignment]

#print axioms eval_controller

end Networks.MatrixGlobal
