import Networks.MatrixGlobalSyntax
import Networks.MatrixBody

/-! Ambient polynomial rows for rank digits, carry and distinguished outputs. -/

noncomputable section

namespace Networks.MatrixRank

open Networks.MatrixClock Networks.MatrixProgram Matrix
open Networks.Dove (Expr Kind)
open Networks.Dove.Expr (var const add mul adj)
open MatrixGlobal (exprSub exprComm)
open scoped Matrix Matrix.Norms.Frobenius

/-- The printed local letters used as sign projections, bit outputs and shift. -/
structure Pins (d k : ℕ) (ι : Type) where
  B : Fin d → Fin k → ι
  C : Fin d → Fin k → ι
  T : Fin d → Fin k → ι
  U : ι

def Pins.Valid {d k : ℕ} {ι : Type} (p : Pins d k ι)
    (types : ι → MatrixGlobal.LetterKind) : Prop :=
  (∀ j r, types (p.B j r) = .projection) ∧ (∀ j r, types (p.C j r) = .projection) ∧
    (∀ j r, types (p.T j r) = .projection) ∧ types p.U = .unitary

inductive Pin (d k : ℕ) where
  | B (j : Fin d) (r : Fin k)
  | C (j : Fin d) (r : Fin k)
  | U
  deriving Fintype

inductive Var (d k : ℕ) (Q ι κ : Type) where
  | global (v : MatrixGlobal.Var Q ι κ)
  | fraction (j : Fin d) (r : Fin (k + 1))
  | split (j : Fin d) (r : Fin k) (s t : Fin 2)
  | rootMap (j : Fin d) (s : Fin 2)
  | reward (j : Fin d)
  deriving Fintype

inductive Row (d k : ℕ) (Q ι κ : Type) where
  | global (r : MatrixGlobal.Row Q ι κ)
  | fractionLocal (j : Fin d) (r : Fin (k + 1))
  | splitLocal (j : Fin d) (r : Fin k) (s t : Fin 2)
  | pinCross (p : Pin d k) (s : Fin 2) (transpose : Bool)
  | splitSource (j : Fin d) (r : Fin k) (s t : Fin 2)
  | splitRange (j : Fin d) (r : Fin k) (s t : Fin 2)
  | carry (j : Fin d)
  | rootSource (j : Fin d) (s t : Fin 2)
  | rootRange (j : Fin d)
  deriving Fintype

variable {N d k : ℕ} {Q ι κ : Type}

abbrev E (d k : ℕ) (Q ι κ : Type) := Expr (Var d k Q ι κ)
abbrev Assignment (N d k : ℕ) (Q ι κ : Type) := Var d k Q ι κ → Mat N

def lift (e : MatrixGlobal.E Q ι κ) : E d k Q ι κ := MatrixGlobal.replace (var ∘ Var.global) e

def pinExpr (p : Pins d k ι) : Pin d k → E d k Q ι κ
  | .B j r => exprSub (mul (const 2) (var (.global (.local (.X (p.B j r)))))) (const 1)
  | .C j r => exprSub (mul (const 2) (var (.global (.local (.X (p.C j r)))))) (const 1)
  | .U => var (.global (.local (.X p.U)))

@[simp] theorem eval_lift (x : Assignment N d k Q ι κ) (e : MatrixGlobal.E Q ι κ) :
    (lift e).eval x = e.eval (x ∘ Var.global) := MatrixGlobal.eval_replace _ _ _

def rawKind (types : ι → MatrixGlobal.LetterKind) : Var d k Q ι κ → Kind
  | .global v => MatrixGlobal.rawKind types v
  | .fraction .. | .reward .. => .proj
  | _ => .contr

def targetExpr (p : Pins d k ι) (j : Fin d) (r : Fin k) : E d k Q ι κ :=
  var (.global (.local (.X (p.T j r))))

/-- One polynomial row per block entry of each rectangular or square Gram equation. -/
def residual (pins : Pins d k ι) (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind)
    (period : ℕ) : Row d k Q ι κ → E d k Q ι κ
  | .global r => lift (MatrixGlobal.residual p types period r)
  | .fractionLocal j r => exprComm (lift MatrixGlobal.clock) (var (.fraction j r))
  | .splitLocal j r s t => exprComm (lift MatrixGlobal.clock) (var (.split j r s t))
  | .pinCross pin s t => exprComm (if t then adj (pinExpr pins pin) else pinExpr pins pin)
      (lift (MatrixGlobal.branch s))
  | .splitSource j r s t => exprSub
      (add (mul (adj (var (.split j r 0 s))) (var (.split j r 0 t)))
        (mul (adj (var (.split j r 1 s))) (var (.split j r 1 t))))
      (if s = t then var (.fraction j r.castSucc) else const 0)
  | .splitRange j r s t => exprSub
      (add (mul (var (.split j r s 0)) (adj (var (.split j r t 0))))
        (mul (var (.split j r s 1)) (adj (var (.split j r t 1)))))
      (if s = t then if s = 0 then targetExpr pins j r else var (.fraction j r.succ)
       else const 0)
  | .carry j => exprSub (var (.fraction j (Fin.last k)))
      (add (mul (mul (lift (MatrixGlobal.branch 0)) (var (.fraction j 0)))
        (adj (lift (MatrixGlobal.branch 0))))
        (mul (mul (lift (MatrixGlobal.branch 1)) (var (.fraction j 0)))
          (adj (lift (MatrixGlobal.branch 1)))))
  | .rootSource j s t => exprSub (mul (adj (var (.rootMap j s))) (var (.rootMap j t)))
      (if s = t then mul (mul (var (.global .root)) (var (.fraction j 0))) (var (.global .root))
       else const 0)
  | .rootRange j => exprSub
      (add (mul (var (.rootMap j 0)) (adj (var (.rootMap j 0))))
        (mul (var (.rootMap j 1)) (adj (var (.rootMap j 1))))) (var (.reward j))

/-- The rank extension retains all ambient clock/controller rows and names the
projection readouts one per coordinate. -/
def system (pins : Pins d k ι) (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind)
    (period : ℕ) : MatrixBody.System d (Var d k Q ι κ) (Row d k Q ι κ) where
  kind := rawKind types
  residual := residual pins p types period
  reward := Var.reward
  reward_proj _ := rfl

def clockValue (x : Assignment N d k Q ι κ) : Mat N := MatrixGlobal.clock.eval (x ∘ Var.global)

def branchValue (x : Assignment N d k Q ι κ) (s : Fin 2) : Mat N :=
  (MatrixGlobal.branch s).eval (x ∘ Var.global)

def targetValue (pins : Pins d k ι) (x : Assignment N d k Q ι κ) (j : Fin d) (r : Fin k) : Mat N :=
  x (.global (.local (.X (pins.T j r))))

def splitMatrix (x : Assignment N d k Q ι κ) (j : Fin d) (r : Fin k) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  fromBlocks (x (.split j r 0 0)) (x (.split j r 0 1)) (x (.split j r 1 0)) (x (.split j r 1 1))

def rootMatrix (x : Assignment N d k Q ι κ) (j : Fin d) : Matrix (Fin N) (Fin N ⊕ Fin N) ℝ :=
  fromCols (x (.rootMap j 0)) (x (.rootMap j 1))

def ambientClockRow (x : Assignment N d k Q ι κ) : Matrix (Fin N) (Fin N ⊕ Fin N) ℝ :=
  fromCols (branchValue x 0) (branchValue x 1)

/-- Each row's norm is at most the square root of the total squared defect. -/
theorem row_le_error [Fintype Q] [Fintype ι] [Fintype κ]
    (pins : Pins d k ι) (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind)
    (period : ℕ) (x : Assignment N d k Q ι κ) (r : Row d k Q ι κ) :
    ‖(residual pins p types period r).eval x‖ ≤ Real.sqrt ((system pins p types period).defect x) := by
  unfold MatrixBody.System.defect
  rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (f := fun i => ‖(residual pins p types period i).eval x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ r)

end Networks.MatrixRank
