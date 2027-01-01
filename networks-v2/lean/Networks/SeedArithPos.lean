import Networks.SeedArithWire

/-! Arithmetic decoding of a tableau position. Each region uses arithmetic
for the column and a fixed finite lookup for the location within the region. -/

namespace Networks.SeedArithPos

open Cslib.Circuits.Boolean.Tableau
open SeedArith SeedArithWire

variable {ι X State : Type} {k : ℕ} [Fintype State]
variable {v : X → ι → ℕ} {T r : X → ℕ}

private theorem selectRegion (k : ℕ) (State : Type) [Fintype State]
    (hT : Rep v T) (hr : Rep v r) {s g f c : X → ℕ}
    (hs : Rep v s) (hg : Rep v g) (hf : Rep v f) (hc : Rep v c) :
    Rep v (fun x =>
      if r x < globStart k (T x) then s x
      else if r x < gfStart k State (T x) then g x
      else if r x < colStart k State (T x) then f x else c x) :=
  hr.ite_lt (globStart_rep k hT) hs
    (hr.ite_lt (gfStart_rep k State hT) hg (hr.ite_lt (colStart_rep k State hT) hf hc))

/-- The tableau decoder's column is an arithmetic function of the time bound and offset. -/
theorem posOf_fst (hT : Rep v T) (hr : Rep v r) :
    Rep v (fun x => (posOf (k := k) (State := State) (T x) (r x)).1) := by
  have hc := (hr.sub (colStart_rep k State hT)).div (Rep.lit (colWidth k))
  refine (selectRegion k State hT hr (hr.div (Rep.lit (scanWidth k)))
    (Rep.lit 0) (Rep.lit 0) hc).of_eq fun x => ?_
  rw [posOf]
  split_ifs <;> rfl

private theorem lookup (f : ℕ → ℕ) {a : X → ℕ} (ha : Rep v a) (n : ℕ) :
    Rep v (fun x => if a x < n then f (a x) else 0) := by
  induction n with
  | zero =>
    exact (Rep.lit 0).of_eq fun x => by simp
  | succ n ih =>
    refine (ha.ite_eq (Rep.lit n) (Rep.lit (f n)) ih).of_eq fun x => ?_
    by_cases h : a x = n
    · simp [h]
    · have hlt : a x < n + 1 ↔ a x < n := by omega
      simp only [h, ite_false, hlt]

private def scanLoc (m : ℕ) : Loc k State := .scan (ScanLoc.ofIdx m)
private noncomputable def globLoc (m : ℕ) : Loc k State := .glob (GlobLoc.ofIdx m)
private noncomputable def gfLoc (m : ℕ) : Loc k State :=
  .gf (GFeat.ofIdx (m / 16)) (gadgetB m) (gadgetJ m)
private def colLoc (m : ℕ) : Loc k State :=
  .col (ColFeat.ofIdx (m / 16)) (gadgetB m) (gadgetJ m)

/-- The indicator of any fixed location is arithmetic. Within each region
only a bounded index into that region's decoder is required. -/
theorem posOf_snd_eq [DecidableEq State] (l : Loc k State) (hT : Rep v T) (hr : Rep v r) :
    Rep v (fun x => (decide ((posOf (k := k) (State := State) (T x) (r x)).2 = l)).toNat) := by
  let hit := fun loc : Loc k State => (decide (loc = l)).toNat
  have hs := hr.mod (Rep.lit (scanWidth k))
  have hg := hr.sub (globStart_rep k hT)
  have hf := hr.sub (gfStart_rep k State hT)
  have hc := (hr.sub (colStart_rep k State hT)).mod (Rep.lit (colWidth k))
  refine (selectRegion k State hT hr (lookup (hit ∘ scanLoc) hs (scanWidth k))
    (lookup (hit ∘ globLoc) hg (globWidth k State)) (lookup (hit ∘ gfLoc) hf (gfWidth State))
    (lookup (hit ∘ colLoc) hc (colWidth k))).of_eq fun x => ?_
  rw [posOf]
  by_cases es : r x < globStart k (T x)
  · rw [ite_eq_left es, ite_eq_left es, ite_eq_left (Nat.mod_lt _ scanWidth_pos)]
    rfl
  by_cases eg : r x < gfStart k State (T x)
  · have h : r x - globStart k (T x) < globWidth k State := by
      unfold gfStart at eg
      omega
    rw [ite_eq_right es, ite_eq_right es, ite_eq_left eg, ite_eq_left eg, ite_eq_left h]
    rfl
  by_cases ef : r x < colStart k State (T x)
  · have h : r x - gfStart k State (T x) < gfWidth State := by
      unfold colStart at ef
      omega
    rw [ite_eq_right es, ite_eq_right es, ite_eq_right eg, ite_eq_right eg, ite_eq_left ef, ite_eq_left ef, ite_eq_left h]
    rfl
  · have h : (r x - colStart k State (T x)) % colWidth k < colWidth k :=
      Nat.mod_lt _ (by simp [colWidth])
    rw [ite_eq_right es, ite_eq_right es, ite_eq_right eg, ite_eq_right eg, ite_eq_right ef, ite_eq_right ef, ite_eq_left h]
    rfl

end Networks.SeedArithPos
