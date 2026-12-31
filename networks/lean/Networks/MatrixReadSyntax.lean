import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

/-! The finite alphabet and register semantics for the packed game reader. -/

namespace Networks.MatrixRead

/-- The held letters, including the adjoint of the shift. -/
inductive Letter where
  | B | D | J | adjJ
  deriving DecidableEq, Repr

instance : Fintype Letter where
  elems := {.B, .D, .J, .adjJ}
  complete x := by cases x <;> simp

/-- Each tick performs at most one arithmetic operation on the registers. -/
inductive Tick where
  | start
  | idle
  | mul (letter : Letter)
  | add (negative : Bool)
  | test
  | reward
  deriving DecidableEq, Repr

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

noncomputable section

variable {N : ℕ}

def Tick.coeff (weight : ℝ) (negative : Bool) : ℝ := if negative then -weight else weight

def Tick.sign (negative : Bool) : ℝ := Tick.coeff (1 / 32) negative

/-- Update the current monomial. The identity on the active corner is `P`. -/
def Tick.nextZ (P : Mat N) (X : Letter → Mat N) (t : Tick) (Z : Mat N) : Mat N :=
  match t with
  | .mul letter => X letter * Z
  | .start | .add _ | .test => P
  | .idle | .reward => Z

/-- Update the current row sum. A test reads the old sum and clears it. -/
def Tick.nextYWith (weight : ℝ) (t : Tick) (Z Y : Mat N) : Mat N :=
  match t with
  | .add negative => Y + coeff weight negative • Z
  | .start | .test => 0
  | .idle | .mul _ | .reward => Y

def Tick.nextY (t : Tick) (Z Y : Mat N) : Mat N := t.nextYWith (1 / 32) Z Y

/-- Register values before tick `i` with all operations in one fixed corner. -/
def runWith (weight : ℝ) (P : Mat N) (X : Letter → Mat N) (tick : ℕ → Tick) : ℕ → Mat N × Mat N
  | 0 => (P, 0)
  | i + 1 => let (z, y) := runWith weight P X tick i
             ((tick i).nextZ P X z, (tick i).nextYWith weight z y)

def run (P : Mat N) (X : Letter → Mat N) (tick : ℕ → Tick) : ℕ → Mat N × Mat N :=
  runWith (1 / 32) P X tick

@[simp] theorem runWith_zero (weight : ℝ) (P : Mat N) (X : Letter → Mat N) (tick : ℕ → Tick) :
    runWith weight P X tick 0 = (P, 0) := rfl

@[simp] theorem runWith_succ (weight : ℝ) (P : Mat N) (X : Letter → Mat N) (tick : ℕ → Tick)
    (i : ℕ) : runWith weight P X tick (i + 1) =
      ((tick i).nextZ P X (runWith weight P X tick i).1,
       (tick i).nextYWith weight (runWith weight P X tick i).1
         (runWith weight P X tick i).2) := rfl

@[simp] theorem run_zero (P : Mat N) (X : Letter → Mat N) (tick : ℕ → Tick) :
    run P X tick 0 = (P, 0) := rfl

@[simp] theorem run_succ (P : Mat N) (X : Letter → Mat N) (tick : ℕ → Tick) (i : ℕ) :
    run P X tick (i + 1) = ((tick i).nextZ P X (run P X tick i).1,
      (tick i).nextY (run P X tick i).1 (run P X tick i).2) := rfl

/-- A finite block of printed ticks acts by a fold on the state at its first level. -/
theorem runWith_segment (weight : ℝ) (P : Mat N) (X : Letter → Mat N) (tick : ℕ → Tick)
    (start : ℕ) (ticks : List Tick)
    (h : ∀ j (hj : j < ticks.length), tick (start + j) = ticks[j]) :
    runWith weight P X tick (start + ticks.length) =
      ticks.foldl (fun s t => (t.nextZ P X s.1, t.nextYWith weight s.1 s.2))
        (runWith weight P X tick start) := by
  induction ticks generalizing start with
  | nil => simp
  | cons t ts ih =>
    have ht : tick start = t := by
      have hh := h 0 (by simp)
      change tick (start + 0) = t at hh
      simpa only [Nat.add_zero] using hh
    have hts (j : ℕ) (hj : j < ts.length) : tick (start + 1 + j) = ts[j] := by
      have hh := h (j + 1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hj)
      change tick (start + (j + 1)) = ts[j] at hh
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hh
    rw [show start + (t :: ts).length = start + 1 + ts.length by
      simp only [List.length_cons]; omega, ih (start + 1) hts, runWith_succ, ht, List.foldl_cons]

end
end Networks.MatrixRead
