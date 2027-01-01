import Networks.SeedArith
import Networks.SeedTableauArithGate

/-! A fixed position in the tableau has a finite transition rule. Arithmetic selects its
initial flag or resolves the rule's two references. -/

namespace Networks.SeedTableauArith

open Cslib.Circuits.Boolean
open Networks.SeedArith
open Turing

variable {X ι : Type} {v : X → ι → ℕ}

/-- An arithmetic branch for each member of a fixed finite set. -/
theorem finiteDispatch {A : Type} [Fintype A] [DecidableEq A] (l : X → A)
    (f : A → X → ℕ) (hEq : ∀ a, Rep v (fun x => (decide (l x = a)).toNat))
    (hf : ∀ a, Rep v (f a)) : Rep v (fun x => f (l x) x) := by
  have within (s : Finset A) : Rep v (fun x => if l x ∈ s then f (l x) x else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Rep.lit (v := v) 0)
    | insert a s _ ih =>
      apply ((hEq a).ifZero ih (hf a)).of_eq
      intro x
      by_cases h : l x = a <;> simp [h]
  simpa using within Finset.univ

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {n T t c : X → ℕ}

private theorem initBit_rep (tm : MultiTapeTM k Bool State) (l : Tableau.Loc k State)
    (hT : Rep v T) (hc : Rep v c) :
    Rep v (fun x => (Tableau.initBit tm (T x) (c x) l).toNat) := by
  cases l with
  | scan l => exact Rep.lit 0
  | glob l => exact Rep.lit 0
  | gf f b j =>
    cases b
    · exact Rep.lit 0
    · exact Rep.lit ((decide (j = 7) && Tableau.gfInit tm f).toNat)
  | col f b j =>
    cases b
    · exact Rep.lit 0
    · by_cases hj : j = 7
      · cases f with
        | inPos => simpa [Tableau.initBit, Tableau.colInit, hj] using hc.eq (Rep.lit 1)
        | head i => simpa [Tableau.initBit, Tableau.colInit, hj] using hc.eq hT
        | cell i s =>
          simpa [Tableau.initBit, Tableau.colInit, hj] using
            (Rep.lit (v := v) (decide (s = none)).toNat)
      · simpa [Tableau.initBit, hj] using (Rep.lit (v := v) 0)

private theorem read_initial_rep (tm : MultiTapeTM k Bool State) (f : Field)
    (l : Tableau.Loc k State) (hT : Rep v T) (hc : Rep v c) :
    Rep v (fun x => f.read (.const (Tableau.initBit tm (T x) (c x) l), [])) := by
  cases f with
  | tag => exact initBit_rep tm l hT hc
  | left | right => exact Rep.lit 0

private theorem read_step_rep (tm : MultiTapeTM k Bool State) (f : Field)
    (l : Tableau.Loc k State)
    (hResolve : ∀ r : Tableau.Ref k State, Rep v (fun x => r.resolve (n x) (T x) (t x) (c x))) :
    Rep v (fun x => f.read ((Tableau.table tm l).1, Tableau.argsOf (Tableau.table tm l).1
      ((Tableau.table tm l).2.1.resolve (n x) (T x) (t x) (c x))
      ((Tableau.table tm l).2.2.resolve (n x) (T x) (t x) (c x)))) := by
  cases f with
  | tag => exact Rep.lit (opTag (Tableau.table tm l).1)
  | left =>
    cases ho : (Tableau.table tm l).1 with
    | const b => simpa [Field.read, ho, Tableau.argsOf] using (Rep.lit (v := v) 0)
    | not | and | or =>
      simpa [Field.read, ho, Tableau.argsOf] using hResolve (Tableau.table tm l).2.1
  | right =>
    cases ho : (Tableau.table tm l).1 with
    | const b | not => simpa [Field.read, ho, Tableau.argsOf] using (Rep.lit (v := v) 0)
    | and | or =>
      simpa [Field.read, ho, Tableau.argsOf] using hResolve (Tableau.table tm l).2.2

/-- Arithmetic representation of a field at a fixed position within its column. -/
theorem gateAt_rep (tm : MultiTapeTM k Bool State) (f : Field) (l : Tableau.Loc k State)
    (hT : Rep v T) (ht : Rep v t) (hc : Rep v c)
    (hResolve : ∀ r : Tableau.Ref k State, Rep v (fun x => r.resolve (n x) (T x) (t x) (c x))) :
    Rep v (fun x => f.read (Tableau.gateAt tm (n x) (T x) (t x) (c x) l)) :=
  (ht.ifZero (read_initial_rep tm f l hT hc) (read_step_rep tm f l hResolve)).of_eq
    fun x => by by_cases h : t x = 0 <;> simp [Tableau.gateAt, h]

end Networks.SeedTableauArith
