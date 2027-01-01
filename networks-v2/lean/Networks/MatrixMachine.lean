import Networks.Stack
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
A finite stack transition with a finite alphabet is a simultaneous rational
register update. Use a binary track for each symbol test, so every register
has the same bounds as the binary stack in `Networks.Stack`. The finite label
records the control state and one top symbol (or the empty tag) per stack.
-/

namespace Networks.MatrixMachine

abbrev Register (ι Γ : Type*) := ι × Option Γ
abbrev Label (Q ι Γ : Type*) := Q × (ι → Option Γ)

/-- Test one symbol on a binary track. The extra track gives a coordinate
with which to distinguish `none` even for an empty symbol type. -/
def bit {Γ : Type*} [DecidableEq Γ] (a : Γ) (k : Option Γ) : Bool :=
  decide (some a = k)

structure Configuration (Q ι Γ : Type*) where
  state : Q
  contents : ι → List Γ

def Configuration.label {Q ι Γ : Type*} (cfg : Configuration Q ι Γ) : Label Q ι Γ :=
  (cfg.state, fun i => (cfg.contents i).head?)

/-- A stack assignment reads only a previous stack, even when its destination
is an entirely different stack. Popping the empty stack leaves it empty. -/
inductive StackOp (ι Γ : Type*)
  | copy (source : ι)
  | clear (source : ι)
  | push (source : ι) (symbol : Γ)
  | pop (source : ι)

namespace StackOp

variable {ι Γ : Type*}

def apply (contents : ι → List Γ) : StackOp ι Γ → List Γ
  | .copy i => contents i
  | .clear _ => []
  | .push i a => a :: contents i
  | .pop i => (contents i).tail

def update [DecidableEq Γ] (tops : ι → Option Γ) (k : Option Γ) :
    StackOp ι Γ → Stack.Update (Register ι Γ)
  | .copy i => .copy (i, k)
  | .clear i => .reset (i, k)
  | .push i a => .push (i, k) (bit a k)
  | .pop i => match tops i with
    | none => .reset (i, k)
    | some a => .pop (i, k) (bit a k)

theorem update_slope [DecidableEq Γ] (tops : ι → Option Γ) (k : Option Γ)
    (op : StackOp ι Γ) : |(op.update tops k).slope| ≤ 4 := by
  cases op with
  | copy i => exact Stack.Update.copy_slope _
  | clear i => exact Stack.Update.reset_slope _
  | push i a => exact Stack.Update.push_slope _ _
  | pop i =>
    cases h : tops i with
    | none => simpa only [update, h] using Stack.Update.reset_slope (i, k)
    | some a => simpa only [update, h] using Stack.Update.pop_slope (i, k) (bit a k)

end StackOp

/-- The actual binary contents of a register. -/
def track {ι Γ : Type*} [DecidableEq Γ] (contents : ι → List Γ) (r : Register ι Γ) :
    List Bool := (contents r.1).map (fun a => bit a r.2)

def registers {ι Γ F : Type*} [DecidableEq Γ] [Field F] (contents : ι → List Γ) :
    Register ι Γ → F := fun r => Stack.encode (track contents r)

section OrderedField

variable {ι Γ F : Type*} [DecidableEq Γ] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem StackOp.update_correct (contents : ι → List Γ) (r : Register ι Γ) (op : StackOp ι Γ) :
    (op.update (fun i => (contents i).head?) r.2).apply (registers contents : _ → F) =
      Stack.encode ((op.apply contents).map fun a => bit a r.2) := by
  cases op with
  | copy i => simp [StackOp.update, StackOp.apply, registers, track]
  | clear i => simp [StackOp.update, StackOp.apply]
  | push i a => simp [StackOp.update, StackOp.apply, registers, track]
  | pop i =>
    cases h : contents i with
    | nil => simp [StackOp.update, StackOp.apply, h]
    | cons a t => simp [StackOp.update, StackOp.apply, registers, track, h]

/-- The track-level tags used in the centres. -/
def trackLabel (tops : ι → Option Γ) (r : Register ι Γ) : Option Bool :=
  (tops r.1).map fun a => bit a r.2

@[simp] theorem top_track (contents : ι → List Γ) (r : Register ι Γ) :
    Stack.top (track contents r) = trackLabel (fun i => (contents i).head?) r := by
  cases h : contents r.1 <;> simp [Stack.top, track, trackLabel, h]

/-- One-hot tracks distinguish every pair of different top-tag vectors. -/
theorem trackLabel_injective : Function.Injective (trackLabel (ι := ι) (Γ := Γ)) := by
  intro a b h
  funext i
  cases ha : a i with
  | none =>
    cases hb : b i with
    | none => rfl
    | some y =>
      have hn := congrFun h (i, none)
      simp [trackLabel, ha, hb] at hn
  | some x =>
    have ht := congrFun h (i, some x)
    cases hb : b i with
    | none => simp [trackLabel, ha, hb] at ht
    | some y =>
      have hy : y = x := by simpa [trackLabel, bit, ha, hb] using ht.symm
      simp [hy]

/-- Two signed affine inequalities are the guard for each track. -/
def centre (tops : ι → Option Γ) (r : Register ι Γ) : ℚ :=
  Stack.centre (trackLabel tops r)

def guard (tops : ι → Option Γ) (x : Register ι Γ → F) : Prop :=
  ∀ r, x r - (centre tops r : F) < 3 / 16 ∧ (centre tops r : F) - x r < 3 / 16

theorem guard_iff (contents : ι → List Γ) (x : Register ι Γ → F)
    (h : ∀ r, |x r - registers contents r| < 1 / 16) (tops : ι → Option Γ) :
    guard tops x ↔ tops = fun i => (contents i).head? := by
  simp only [guard, centre, Stack.cast_centre, ← neg_sub (x _) (Stack.centre _),
    neg_lt, ← abs_lt, and_comm]
  constructor
  · intro ht
    apply trackLabel_injective
    funext r
    rw [← top_track]
    exact (Stack.stable_centre_test (track contents r) (x r) (h r) _).mp (ht r)
  · intro ht r
    subst tops
    exact (Stack.stable_centre_test (track contents r) (x r) (h r) _).mpr (top_track contents r).symm

end OrderedField

structure Transition (Q ι Γ Instr : Type*) where
  next : Q
  instruction : Instr
  operation : ι → StackOp ι Γ

structure Controller (Q ι Γ Instr : Type*) where
  transition : Label Q ι Γ → Transition Q ι Γ Instr

namespace Controller

variable {Q ι Γ Instr : Type*}

def step (c : Controller Q ι Γ Instr) (cfg : Configuration Q ι Γ) : Configuration Q ι Γ :=
  let t := c.transition cfg.label
  ⟨t.next, fun i => (t.operation i).apply cfg.contents⟩

def run (c : Controller Q ι Γ Instr) (initial : Configuration Q ι Γ) :
    ℕ → Configuration Q ι Γ
  | 0 => initial
  | n + 1 => c.step (c.run initial n)

def instructionAt (c : Controller Q ι Γ Instr) (initial : Configuration Q ι Γ) (n : ℕ) : Instr :=
  (c.transition (c.run initial n).label).instruction

def affineUpdate [DecidableEq Γ] (c : Controller Q ι Γ Instr) (a : Label Q ι Γ)
    (r : Register ι Γ) : Stack.Update (Register ι Γ) :=
  ((c.transition a).operation r.1).update a.2 r.2

theorem affineUpdate_slope [DecidableEq Γ] (c : Controller Q ι Γ Instr) (a : Label Q ι Γ)
    (r : Register ι Γ) : |(c.affineUpdate a r).slope| ≤ 4 := StackOp.update_slope _ _ _

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [DecidableEq Γ]

theorem affineUpdate_step (c : Controller Q ι Γ Instr) (cfg : Configuration Q ι Γ) :
    ∀ r, ((c.affineUpdate cfg.label r).apply (registers cfg.contents) : F) =
      registers (c.step cfg).contents r := by
  intro r
  exact StackOp.update_correct cfg.contents r ((c.transition cfg.label).operation r.1)

/-- The induced exact trajectory has affine register dynamics at every tick. -/
theorem affineUpdate_run (c : Controller Q ι Γ Instr) (initial : Configuration Q ι Γ) (n : ℕ) :
    ∀ r, ((c.affineUpdate (c.run initial n).label r).apply
        (registers (c.run initial n).contents) : F) = registers (c.run initial (n + 1)).contents r :=
  c.affineUpdate_step (c.run initial n)

end Controller

namespace TM0

open Turing

variable {Γ Λ Instr : Type*} [Inhabited Γ] [Inhabited Λ]

abbrev StackCfg (Γ Λ : Type*) := Configuration (Λ × Γ) Dir Γ

/-- The state holds the tape head symbol. Moving transfers that symbol to the
opposite stack and uses blank if the stack in the direction of motion is empty. -/
def controller (M : Turing.TM0.Machine Γ Λ) (emit : Λ → Γ → Instr) (idle : Instr) :
    Controller (Λ × Γ) Dir Γ Instr where
  transition a :=
    let (q, head) := a.1
    let tops := a.2
    match M q head with
    | none => ⟨(q, head), idle, .copy⟩
    | some (q', .write symbol) => ⟨(q', symbol), emit q head, .copy⟩
    | some (q', .move .left) =>
      ⟨(q', (tops .left).getD default), emit q head, fun
        | .left => .pop .left
        | .right => .push .right head⟩
    | some (q', .move .right) =>
      ⟨(q', (tops .right).getD default), emit q head, fun
        | .left => .push .left head
        | .right => .pop .right⟩

/-- Read the two finite contents as portions of the Mathlib tape with
implicit blank tails. -/
def toTM (cfg : StackCfg Γ Λ) : Turing.TM0.Cfg Γ Λ :=
  ⟨cfg.state.1, ⟨cfg.state.2, ListBlank.mk (cfg.contents .left),
    ListBlank.mk (cfg.contents .right)⟩⟩

def initial (input : List Γ) : StackCfg Γ Λ :=
  ⟨(default, input.headI), fun | .left => [] | .right => input.tail⟩

@[simp] theorem toTM_initial (input : List Γ) :
    toTM (initial (Λ := Λ) input) = Turing.TM0.init input := rfl

private theorem headI_eq (xs : List Γ) : xs.headI = xs.head?.getD default := by
  cases xs <;> rfl

/-- Exactly one controller tick implements each Mathlib TM0 step. When the
machine has halted, the controller holds its configuration and outputs idle. -/
theorem toTM_step (M : Turing.TM0.Machine Γ Λ) (emit : Λ → Γ → Instr) (idle : Instr)
    (cfg : StackCfg Γ Λ) :
    toTM ((controller M emit idle).step cfg) = (Turing.TM0.step M (toTM cfg)).getD (toTM cfg) := by
  rcases cfg with ⟨⟨q, a⟩, s⟩
  cases hstep : M q a with
  | none => simp [Controller.step, Configuration.label, controller, toTM, Turing.TM0.step, hstep,
      StackOp.apply]
  | some tr =>
    rcases tr with ⟨q', act⟩
    cases act with
    | write symbol =>
      simp [Controller.step, Configuration.label, controller, toTM, Turing.TM0.step, hstep,
        StackOp.apply]
    | move d =>
      cases d <;> simp [Controller.step, Configuration.label, controller, toTM, Turing.TM0.step,
        hstep, StackOp.apply, Tape.move, headI_eq]

/-- Totalize a halted machine by holding the terminal configuration. -/
def run (M : Turing.TM0.Machine Γ Λ) (cfg : Turing.TM0.Cfg Γ Λ) : ℕ → Turing.TM0.Cfg Γ Λ
  | 0 => cfg
  | n + 1 => let x := run M cfg n; (Turing.TM0.step M x).getD x

theorem toTM_run (M : Turing.TM0.Machine Γ Λ) (emit : Λ → Γ → Instr) (idle : Instr)
    (cfg : StackCfg Γ Λ) (n : ℕ) :
    toTM ((controller M emit idle).run cfg n) = run M (toTM cfg) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Controller.run, toTM_step, ih, run]

end TM0

end Networks.MatrixMachine

#print axioms Networks.MatrixMachine.guard_iff
#print axioms Networks.MatrixMachine.Controller.affineUpdate_run
#print axioms Networks.MatrixMachine.TM0.toTM_run
