import Networks.MatrixStationary
import Networks.DoveSyntax
import Mathlib.Tactic.DeriveFintype

/-! A finite rational expression for every stationary controller row. The
clock increment is a letter, so changing the clock period does not change
this list of expressions. -/

noncomputable section
namespace Networks.MatrixProgram

open Networks.MatrixClock Networks.MatrixMachine.History
open Networks.Dove (Expr)
open scoped Matrix Matrix.Norms.Frobenius
variable {N T : ℕ} {Q ι κ : Type}

structure Fixed (Q ι κ : Type) where
  init : Q
  initial : κ → ℚ × ℚ
  test : Q → Option κ
  next : Q → Bool → Q
  output : Q → Bool → Op ι
  slope : Q → Bool → κ → ℚ
  offset : Q → Bool → κ → ℚ × ℚ

namespace Fixed

def value (T : ℕ) (u : ℚ × ℚ) : ℝ := u.1 + (u.2 : ℝ) * increment T

def control (p : Fixed Q ι κ) (T : ℕ) : Control Q ι κ where
  init := p.init
  initial i := value T (p.initial i)
  test := p.test
  next := p.next
  output := p.output
  slope q b i := p.slope q b i
  offset q b i := value T (p.offset q b i)

inductive Var (Q ι κ : Type) where
  | U | K | H | Z | Y | inc
  | P (q : Q)
  | C (i : κ)
  | F (i : κ)
  | B (i : κ)
  | X (l : ι)
  deriving Fintype

inductive Row (Q ι κ : Type) where
  | clockFlag | clockUpdate | initialState | clockCommFlag | resetZ | resetY
  | nextState (q : Q) (b : Bool)
  | counterInit (i : κ)
  | counterUpdate (i : κ) (q : Q) (b : Bool)
  | zeroTest (i : κ)
  | positiveTest (i : κ)
  | counterCommFlag (i : κ)
  | counterCommState (i : κ) (q : Q)
  | counterCommZero (i j : κ)
  | clockCommState (q : Q)
  | clockCommZero (j : κ)
  | letterComm (l : ι)
  | writeZ (q : Q) (b : Bool)
  | writeY (q : Q) (b : Bool)
  | test (q : Q) (b : Bool)
  deriving Fintype

abbrev E (Q ι κ : Type) := Expr (Var Q ι κ)

def assignment (m : Local N Q ι κ) (T : ℕ) : Var Q ι κ → Mat N
  | .U => m.U
  | .K => m.K
  | .H => m.H
  | .Z => m.Z
  | .Y => m.Y
  | .inc => increment T • 1
  | .P q => m.P q
  | .C i => m.C i
  | .F i => m.F i
  | .B i => m.B i
  | .X l => m.X l

open Networks.Dove.Expr (var const mul add adj)

def minus (x y : E Q ι κ) : E Q ι κ := add x (mul (const (-1)) y)
def comp (x : E Q ι κ) : E Q ι κ := minus (const 1) x
def bracket (x y : E Q ι κ) : E Q ι κ := minus (mul x y) (mul y x)
def adv (x : E Q ι κ) : E Q ι κ := mul (mul (adj (var .U)) x) (var .U)
def affine (u : ℚ × ℚ) : E Q ι κ := add (const u.1) (mul (const u.2) (var .inc))

def guard (p : Fixed Q ι κ) (q : Q) (b : Bool) : E Q ι κ :=
  match p.test q with
  | none => const 1
  | some i => if b then var (.F i) else comp (var (.F i))

def gate (p : Fixed Q ι κ) (q : Q) (b : Bool) : E Q ι κ :=
  mul (mul (comp (var .H)) (var (.P q))) (p.guard q b)

def letter : Op ι → E Q ι κ
  | .letter l => var (.X l)
  | .idle => const 1
  | _ => const 0

def restart : Op ι → E Q ι κ
  | .clear | .term _ => const 1
  | _ => const 0

def keep : Op ι → E Q ι κ
  | .clear => const 0
  | _ => const 1

def addend : Op ι → E Q ι κ
  | .term b => if b then mul (const (-1)) (var .inc) else var .inc
  | _ => const 0

def residual (p : Fixed Q ι κ) : Row Q ι κ → E Q ι κ
  | .clockFlag => mul (minus (var .K) (comp (var .inc))) (var .H)
  | .clockUpdate => add (minus (minus (adv (var .K)) (var .K)) (var .inc)) (var .H)
  | .initialState => mul (comp (adv (var (.P p.init)))) (var .H)
  | .nextState q b => mul (comp (adv (var (.P (p.next q b))))) (p.gate q b)
  | .counterInit i => mul (minus (adv (var (.C i))) (affine (p.initial i))) (var .H)
  | .counterUpdate i q b => mul (minus (minus (adv (var (.C i)))
      (mul (const (p.slope q b i)) (var (.C i)))) (affine (p.offset q b i))) (p.gate q b)
  | .zeroTest i => mul (var (.C i)) (var (.F i))
  | .positiveTest i => mul (minus (minus (var (.C i)) (var .inc)) (var (.B i))) (comp (var (.F i)))
  | .counterCommFlag i => bracket (var (.C i)) (var .H)
  | .counterCommState i q => bracket (var (.C i)) (var (.P q))
  | .counterCommZero i j => bracket (var (.C i)) (var (.F j))
  | .clockCommFlag => bracket (var .K) (var .H)
  | .clockCommState q => bracket (var .K) (var (.P q))
  | .clockCommZero j => bracket (var .K) (var (.F j))
  | .letterComm l => bracket (var (.X l)) (var .U)
  | .resetZ => mul (minus (adv (var .Z)) (const 1)) (var .H)
  | .resetY => mul (adv (var .Y)) (var .H)
  | .writeZ q b => mul (minus (minus (adv (var .Z)) (restart (p.output q b)))
      (mul (letter (p.output q b)) (var .Z))) (p.gate q b)
  | .writeY q b => mul (minus (minus (adv (var .Y)) (mul (keep (p.output q b)) (var .Y)))
      (mul (addend (p.output q b)) (var .Z))) (p.gate q b)
  | .test q b => match p.output q b with
    | .clear => mul (var .Y) (p.gate q b)
    | _ => const 0

variable (m : Local N Q ι κ) (p : Fixed Q ι κ)

@[simp] theorem eval_minus (u v : E Q ι κ) :
    (minus u v).eval (assignment m T) =
      u.eval (assignment m T) - v.eval (assignment m T) := by
  simp [minus, Dove.Expr.eval, sub_eq_add_neg]

@[simp] theorem eval_affine (u : ℚ × ℚ) :
    (affine u).eval (assignment m T) = value T u • (1 : Mat N) := by
  simp [affine, Dove.Expr.eval, assignment, value, add_smul, smul_smul, mul_comm (increment T)]

@[simp] theorem eval_gate (q : Q) (b : Bool) :
    (p.gate q b).eval (assignment m T) = m.gate (p.control T) q b := by
  unfold gate Local.gate
  simp only [Dove.Expr.eval, assignment, guard, Local.guard, control]
  cases p.test q <;> cases b <;>
    simp [comp, Dove.Expr.eval, assignment]

@[simp] theorem eval_letter (o : Op ι) :
    (letter o).eval (assignment m T) = o.factor m.X := by
  cases o <;> simp [letter, Op.factor, Dove.Expr.eval, assignment]

@[simp] theorem eval_restart (o : Op ι) :
    (restart o).eval (assignment m T) = o.restart • (1 : Mat N) := by
  cases o <;> simp [restart, Op.restart, Dove.Expr.eval]

@[simp] theorem eval_keep (o : Op ι) :
    (keep o).eval (assignment m T) = o.keep • (1 : Mat N) := by
  cases o <;> simp [keep, Op.keep, Dove.Expr.eval]

@[simp] theorem eval_addend (o : Op ι) :
    (addend o).eval (assignment m T) = o.addend T • (1 : Mat N) := by
  cases o with
  | term b => cases b <;> simp [addend, Op.addend, Dove.Expr.eval, assignment, increment]
  | _ => simp [addend, Op.addend, Dove.Expr.eval]

/-- Exactly the type conditions used on the level. Positivity of the
counter slacks is required only by the zero test. -/
structure Valid (m : Local N Q ι κ) : Prop where
  unitary : m.Uᵀ * m.U = 1
  contract : Contraction m.U
  counter : Contraction m.K
  flag_project : Capacity.Edge.IsProjection m.H
  state_project : ∀ q, Capacity.Edge.IsProjection (m.P q)
  zero_project : ∀ i, Capacity.Edge.IsProjection (m.F i)
  slack_pos : ∀ i, (m.B i).PosSemidef
  letter : ∀ i, Contraction (m.X i)
  zc : Contraction m.Z
  yc : Contraction m.Y

variable {m p}
set_option maxHeartbeats 1500000 in
theorem rows_of_eval {e : ℝ} (he : 0 ≤ e) (hm : Valid m)
    (h : ∀ j, ‖(p.residual j).eval (assignment m T)‖ ≤ e) :
    m.OutputRows (p.control T) T e where
  nonneg := he
  unitary := hm.unitary
  contract := hm.contract
  counter := hm.counter
  flag_project := hm.flag_project
  state_project := hm.state_project
  zero_project := hm.zero_project
  slack_pos := hm.slack_pos
  letter := hm.letter
  zc := hm.zc
  yc := hm.yc
  clock_flag := by
    simpa [residual, Dove.Expr.eval, assignment, comp, sub_smul] using h (.clockFlag)
  clock_update := by
    simpa [residual, Dove.Expr.eval, assignment, adv, Local.advance] using h (.clockUpdate)
  initial_state := by
    simpa [residual, Dove.Expr.eval, assignment, comp, adv, Local.advance, control] using h (.initialState)
  next_state q b := by
    simpa [residual, Dove.Expr.eval, assignment, comp, adv, Local.advance, control] using h (.nextState q b)
  counter_initial i := by
    simpa [residual, Dove.Expr.eval, assignment, adv, Local.advance, control] using h (.counterInit i)
  counter_update i q b := by
    simpa [residual, Dove.Expr.eval, assignment, adv, Local.advance, control, smul_mul_assoc] using h (.counterUpdate i q b)
  zero_test i := by
    simpa [residual, Dove.Expr.eval, assignment] using h (.zeroTest i)
  positive_test i := by
    simpa [residual, Dove.Expr.eval, assignment, comp] using h (.positiveTest i)
  counter_comm_flag i := by
    simpa [residual, Dove.Expr.eval, assignment, bracket] using h (.counterCommFlag i)
  counter_comm_state i q := by
    simpa [residual, Dove.Expr.eval, assignment, bracket] using h (.counterCommState i q)
  counter_comm_zero i j := by
    simpa [residual, Dove.Expr.eval, assignment, bracket] using h (.counterCommZero i j)
  clock_comm_flag := by
    simpa [residual, Dove.Expr.eval, assignment, bracket] using h (.clockCommFlag)
  clock_comm_state q := by
    simpa [residual, Dove.Expr.eval, assignment, bracket] using h (.clockCommState q)
  clock_comm_zero j := by
    simpa [residual, Dove.Expr.eval, assignment, bracket] using h (.clockCommZero j)
  comm l := by
    simpa [residual, Dove.Expr.eval, assignment, bracket] using h (.letterComm l)
  resetZ := by
    simpa [residual, Dove.Expr.eval, assignment, adv, Local.advance] using h (.resetZ)
  resetY := by
    simpa [residual, Dove.Expr.eval, assignment, adv, Local.advance] using h (.resetY)
  writeZ q b := by
    simpa [residual, Dove.Expr.eval, assignment, adv, Local.advance, control] using h (.writeZ q b)
  writeY q b := by
    simpa [residual, Dove.Expr.eval, assignment, adv, Local.advance, control, smul_mul_assoc] using h (.writeY q b)
  test q b ht := by
    change p.output q b = .clear at ht
    simpa [residual, ht, Dove.Expr.eval, assignment] using h (.test q b)

end Fixed
end Networks.MatrixProgram

#print axioms Networks.MatrixProgram.Fixed.rows_of_eval

