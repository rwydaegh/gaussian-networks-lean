import Networks.SeedTableauArithLocal
import Networks.SeedArithPos
import Networks.SeedArithWire

/-! Arithmetic expressions for all three fields of a tableau gate, at its global wire
index. Their evaluation only needs the length, clock and wire address. -/

namespace Networks.SeedTableauArith

open Cslib.Circuits.Boolean
open Networks.SeedArith Networks.SeedTableau
open Turing

variable {X ι : Type} {v : X → ι → ℕ}
variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {n T g i : X → ℕ}

private theorem firstGate_rep (f : Field) (hg : Rep v g) :
    Rep v (fun x => f.read (.const (decide (g x = 1)), [])) := by
  cases f with
  | tag => exact hg.eq (Rep.lit 1)
  | left | right => exact Rep.lit 0

private theorem rawField_rep (tm : MultiTapeTM k Bool State) (f : Field)
    (hn : Rep v n) (hT : Rep v T) (hg : Rep v g) :
    Rep v (fun x => f.read (Tableau.gateCode tm (n x) (T x) (g x))) := by
  let t (x : X) := (g x - 2) / Tableau.blockSize k State (T x)
  let r (x : X) := (g x - 2) % Tableau.blockSize k State (T x)
  let loc (x : X) := Tableau.posOf (k := k) (State := State) (T x) (r x)
  have hBlock := SeedArithWire.blockSize_rep k State hT
  have ht : Rep v t := (hg.sub (Rep.lit 2)).div hBlock
  have hr : Rep v r := (hg.sub (Rep.lit 2)).mod hBlock
  have hc : Rep v (fun x => (loc x).1) := SeedArithPos.posOf_fst hT hr
  have hGate : Rep v (fun x => f.read (Tableau.gateAt tm (n x) (T x) (t x) (loc x).1 (loc x).2)) :=
    finiteDispatch (fun x => (loc x).2)
      (fun l x => f.read (Tableau.gateAt tm (n x) (T x) (t x) (loc x).1 l))
      (fun l => SeedArithPos.posOf_snd_eq l hT hr)
      (fun l => gateAt_rep tm f l hT ht hc (fun ref => SeedArithWire.resolve_rep ref hn hT ht hc))
  apply (hg.ite_lt (Rep.lit 2) (firstGate_rep f hg) hGate).of_eq
  intro x
  by_cases hx : g x < 2 <;> simp [Tableau.gateCode, hx, t, loc, r]

private theorem inputField_rep (f : Field) (hi : Rep v i) :
    Rep v (fun x => f.inputValue (i x)) := by
  cases f with
  | tag => exact Rep.lit 5
  | left => exact hi
  | right => exact Rep.lit 0

/-- Each gate field is an expression in the input length, time bound and wire index. -/
theorem fieldValue_rep (tm : MultiTapeTM k Bool State) (f : Field)
    (hn : Rep v n) (hT : Rep v T) (hi : Rep v i) :
    Rep v (fun x => fieldValue tm f (n x) (T x) (i x)) :=
  (hi.ite_lt hn (inputField_rep f hi) (rawField_rep tm f hn hT (hi.sub hn))).of_eq
    fun x => by by_cases hx : i x < n x <;> simp [fieldValue, gateCode, hx]

theorem gateTag_rep (tm : MultiTapeTM k Bool State)
    (hn : Rep v n) (hT : Rep v T) (hi : Rep v i) :
    Rep v (fun x => gateTag tm (n x) (T x) (i x)) :=
  fieldValue_rep tm .tag hn hT hi

theorem gateLeft_rep (tm : MultiTapeTM k Bool State)
    (hn : Rep v n) (hT : Rep v T) (hi : Rep v i) :
    Rep v (fun x => gateLeft tm (n x) (T x) (i x)) :=
  fieldValue_rep tm .left hn hT hi

theorem gateRight_rep (tm : MultiTapeTM k Bool State)
    (hn : Rep v n) (hT : Rep v T) (hi : Rep v i) :
    Rep v (fun x => gateRight tm (n x) (T x) (i x)) :=
  fieldValue_rep tm .right hn hT hi

end Networks.SeedTableauArith

#print axioms Networks.SeedTableauArith.gate_eq_decode
#print axioms Networks.SeedTableauArith.fieldValue_rep
