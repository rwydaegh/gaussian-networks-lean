import Networks.SeedArith
import Networks.SeedTableau

/-! Arithmetic expressions for the wire addresses of the uniform Boolean tableau. -/

namespace Networks.SeedArithWire

open Cslib.Circuits.Boolean Networks.SeedArith

variable {X ι : Type} {v : X → ι → ℕ}
variable {n T t c j : X → ℕ}

/-- The scan uses `2T+1` columns. -/
theorem numCols_rep (hT : Rep v T) : Rep v (fun x => Tableau.numCols (T x)) :=
  ((Rep.lit 2).mul hT).add (Rep.lit 1)

theorem globStart_rep (k : ℕ) (hT : Rep v T) : Rep v (fun x => Tableau.globStart k (T x)) :=
  (numCols_rep hT).mul (Rep.lit (Tableau.scanWidth k))

theorem gfStart_rep (k : ℕ) (State : Type) [Fintype State] (hT : Rep v T) :
    Rep v (fun x => Tableau.gfStart k State (T x)) :=
  (globStart_rep k hT).add (Rep.lit (Tableau.globWidth k State))

theorem colStart_rep (k : ℕ) (State : Type) [Fintype State] (hT : Rep v T) :
    Rep v (fun x => Tableau.colStart k State (T x)) :=
  (gfStart_rep k State hT).add (Rep.lit (Tableau.gfWidth State))

theorem blockSize_rep (k : ℕ) (State : Type) [Fintype State] (hT : Rep v T) :
    Rep v (fun x => Tableau.blockSize k State (T x)) :=
  (colStart_rep k State hT).add ((numCols_rep hT).mul (Rep.lit (Tableau.colWidth k)))

theorem numGates_rep (k : ℕ) (State : Type) [Fintype State] (hT : Rep v T) :
    Rep v (fun x => Tableau.numGates k State (T x)) :=
  (Rep.lit 2).add ((hT.add (Rep.lit 1)).mul (blockSize_rep k State hT))

theorem wireCount_rep (k : ℕ) (State : Type) [Fintype State] (hn : Rep v n) (hT : Rep v T) :
    Rep v (fun x => Networks.SeedTableau.wireCount k State (n x) (T x)) :=
  hn.add (numGates_rep k State hT)

/-- A fixed polynomial deadline is an arithmetic expression in the input length. -/
theorem timeBound_rep (a d : ℕ) (hn : Rep v n) :
    Rep v (fun x => Networks.SeedTableau.timeBound a d (n x)) :=
  (((Rep.lit a).mul ((hn.add (Rep.lit 1)).pow d)).add hn).add (Rep.lit 1)

variable {k : ℕ} {State : Type} [Fintype State]

/-- All feature numbers in a fixed location are constants of the arithmetic expression. -/
theorem offset_rep (l : Tableau.Loc k State) (hT : Rep v T) (hc : Rep v c) :
    Rep v (fun x => l.offset (T x) (c x)) := by
  cases l with
  | scan l => exact (hc.mul (Rep.lit (Tableau.scanWidth k))).add (Rep.lit l.idx)
  | glob l => exact (globStart_rep k hT).add (Rep.lit l.idx)
  | gf f b j => exact (gfStart_rep k State hT).add (Rep.lit (Tableau.gadgetIdx f.idx b j))
  | col f b j => exact ((colStart_rep k State hT).add
      (hc.mul (Rep.lit (Tableau.colWidth k)))).add (Rep.lit (Tableau.gadgetIdx f.idx b j))

/-- Address the location in one block by its column offset and the block start. -/
theorem wire_rep (l : Tableau.Loc k State) (hn : Rep v n) (hT : Rep v T) (ht : Rep v t)
    (hc : Rep v c) : Rep v (fun x => Tableau.wire (n x) (T x) (t x) l (c x)) :=
  ((hn.add (Rep.lit 2)).add (ht.mul (blockSize_rep k State hT))).add (offset_rep l hT hc)

theorem outputIndex_rep (k : ℕ) (State : Type) [Fintype State] (s : Option Bool)
    (hn : Rep v n) (hT : Rep v T) (hj : Rep v j) :
    Rep v (fun x => Networks.SeedTableau.outputIndex k State (n x) (T x) (j x) s) :=
  wire_rep (.col (.cell (Fin.last k) s) true 7) hn hT hT (hT.add hj)

private theorem colSel_rep (cs : Tableau.ColSel) (hT : Rep v T) (hc : Rep v c) :
    Rep v (fun x => cs.apply (T x) (c x)) := by
  cases cs with
  | same => exact hc
  | prev => exact hc.sub (Rep.lit 1)
  | next => exact hc.add (Rep.lit 1)
  | last => exact (Rep.lit 2).mul hT

private theorem inRange_ite_rep {a b : X → ℕ} (hn : Rep v n) (hc : Rep v c)
    (ha : Rep v a) (hb : Rep v b) :
    Rep v (fun x => if 1 ≤ c x ∧ c x ≤ n x then a x else b x) :=
  ((Rep.lit 1).ite_le hc (hc.ite_le hn ha hb) hb).of_eq fun x => by
    by_cases h₁ : 1 ≤ c x <;> by_cases h₂ : c x ≤ n x <;> simp [h₁, h₂]

private theorem guard_ite_rep {a b : X → ℕ} (g : Tableau.Guard) (hn : Rep v n)
    (hT : Rep v T) (hc : Rep v c) (ha : Rep v a) (hb : Rep v b) :
    Rep v (fun x => if g.test (n x) (T x) (c x) then a x else b x) := by
  cases g with
  | always => simpa [Tableau.Guard.test] using ha
  | pos => simpa [Tableau.Guard.test] using (Rep.lit 1).ite_le hc ha hb
  | ltLast =>
    simpa [Tableau.Guard.test] using (hc.add (Rep.lit 1)).ite_lt (numCols_rep hT) ha hb
  | inRange => simpa [Tableau.Guard.test] using inRange_ite_rep hn hc ha hb
  | outRange =>
    refine (inRange_ite_rep hn hc hb ha).of_eq fun x => ?_
    by_cases h : 1 ≤ c x ∧ c x ≤ n x <;> simp [Tableau.Guard.test, h]
  | isZero => simpa [Tableau.Guard.test] using hc.ite_eq (Rep.lit 0) ha hb
  | isEnd => simpa [Tableau.Guard.test] using hc.ite_eq (hn.add (Rep.lit 1)) ha hb
  | leEnd => simpa [Tableau.Guard.test] using inRange_ite_rep (hn.add (Rep.lit 1)) hc ha hb

/-- The arithmetic address of a fixed symbolic reference, including its boundary guard. -/
theorem resolve_rep (r : Tableau.Ref k State) (hn : Rep v n) (hT : Rep v T) (ht : Rep v t)
    (hc : Rep v c) : Rep v (fun x => r.resolve (n x) (T x) (t x) (c x)) := by
  cases r with
  | fls => exact hn
  | tru => exact hn.add (Rep.lit 1)
  | inp => exact inRange_ite_rep hn hc (hc.sub (Rep.lit 1)) hn
  | node prev l cs g =>
    have hp : Rep v (fun x => if prev then t x - 1 else t x) := by
      cases prev
      · simpa using ht
      · simpa using ht.sub (Rep.lit 1)
    exact guard_ite_rep g hn hT hc (wire_rep l hn hT hp (colSel_rep cs hT hc)) hn

end Networks.SeedArithWire
