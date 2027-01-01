import Networks.SeedTableau

/-! Natural-number gate descriptions used by the counter printer. -/

namespace Networks.SeedTableauArith

open Cslib.Circuits.Boolean
open Networks.SeedCircuit Networks.SeedTableau
open Turing

/-- Gate operation, first address, or second address. -/
inductive Field where
  | tag
  | left
  | right

/-- Tableau tags for false, true, negation, conjunction and disjunction. -/
def opTag : Op → ℕ
  | .const b => b.toNat
  | .not => 2
  | .and => 3
  | .or => 4

def Field.inputValue (f : Field) (i : ℕ) : ℕ :=
  match f with
  | .tag => 5
  | .left => i
  | .right => 0

def Field.read (f : Field) (p : Op × List ℕ) : ℕ :=
  match f with
  | .tag => opTag p.1
  | .left => p.2.headD 0
  | .right => p.2.getD 1 0

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- At input wire i the code has tag 5 and first address i. -/
noncomputable def fieldValue (tm : MultiTapeTM k Bool State) (f : Field) (n T i : ℕ) : ℕ :=
  match gateCode tm n T i with
  | none => f.inputValue i
  | some p => f.read p

noncomputable abbrev gateTag (tm : MultiTapeTM k Bool State) := fieldValue tm .tag
noncomputable abbrev gateLeft (tm : MultiTapeTM k Bool State) := fieldValue tm .left
noncomputable abbrev gateRight (tm : MultiTapeTM k Bool State) := fieldValue tm .right

/-- Interpret the three arithmetic fields as one Boolean gate. -/
def decode {m : ℕ} (tag left right : ℕ) : Gate m :=
  match tag with
  | 0 => .const false
  | 1 => .const true
  | 2 => .not left
  | 3 => .and left right
  | 4 => .or left right
  | _ => if hi : left < m then .input ⟨left, hi⟩ else .const false

theorem gate_eq_decode (tm : MultiTapeTM k Bool State) (m T i : ℕ) :
    gate tm m T i =
      decode (gateTag tm m T i) (gateLeft tm m T i) (gateRight tm m T i) := by
  by_cases hi : i < m
  · simp [gate, fieldValue, gateCode, Field.inputValue, decode, hi]
  · simp only [gate, dite_eq_right hi, fieldValue, gateCode, ite_eq_right hi]
    rcases Tableau.gateCode tm m T (i - m) with ⟨op, args⟩
    cases op with
    | const value => cases value <;> rfl
    | not | and | or => rfl

end Networks.SeedTableauArith
