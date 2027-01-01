import Networks.ICSumTableBoxesBase
import Networks.RangeRational
import Mathlib.Data.List.GetD

/-! Computing rational endpoints of a finite table cell. The time
coordinate of every test is reduced modulo the positive block length. -/

noncomputable section

namespace Networks.ICSum

open Capacity

variable {α : Type} [Primcodable α]

private abbrev Test := ℕ × QCode

private def extreme (b : Bool) (x y : QCode) : QCode :=
  if b then (if x.val < y.val then x else y) else
    (if x.val < y.val then y else x)

private def step (b : Bool) (n i : ℕ) (shift : QCode) (p : Test × Bool)
    (acc : QCode) : QCode :=
  if p.1.1 % (n+1) = i ∧ p.2 = b then
    extreme b (QCode.add p.1.2 (QCode.neg shift)) acc
  else acc

def qLower (n : ℕ) (l : List (ℕ × QCode)) (bits : List Bool) (shift : QCode)
    (t i : ℕ) : QCode :=
  (l.zip bits).foldr (step false n i shift) (0,t,0)

def qUpper (n : ℕ) (l : List (ℕ × QCode)) (bits : List Bool) (shift : QCode)
    (t i : ℕ) : QCode :=
  (l.zip bits).foldr (step true n i shift) (t,0,0)

private theorem extreme_false (x y : QCode) :
    (extreme false x y).val = max x.val y.val := by
  by_cases h : x.val < y.val
  · simp [extreme, h, max_eq_right h.le]
  · simp [extreme, h, max_eq_left (le_of_not_gt h)]

private theorem extreme_true (x y : QCode) :
    (extreme true x y).val = min x.val y.val := by
  by_cases h : x.val < y.val
  · simp [extreme, h, min_eq_left h.le]
  · simp [extreme, h, min_eq_right (le_of_not_gt h)]

theorem qLower_val (n : ℕ) (l : List (ℕ × QCode)) (bits : List Bool)
    (shift : Fin (n+1) → QCode) (t : ℕ) (i : Fin (n+1)) :
    (qLower n l bits (shift i) t i.val).val =
      lower (l.map (fun p => (Fin.ofNat (n+1) p.1,p.2.val))) bits
        (fun j => (shift j).val) t i := by
  unfold qLower lower
  induction l generalizing bits with
  | nil => simp [QCode.val]
  | cons p l ih =>
    cases bits with
    | nil => simp [QCode.val]
    | cons b bits =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldr_cons]
      unfold step at *
      rw [apply_ite QCode.val, extreme_false, QCode.val_add, QCode.val_neg, ih]
      simp only [Fin.ext_iff, sub_eq_add_neg]
      rfl

theorem qUpper_val (n : ℕ) (l : List (ℕ × QCode)) (bits : List Bool)
    (shift : Fin (n+1) → QCode) (t : ℕ) (i : Fin (n+1)) :
    (qUpper n l bits (shift i) t i.val).val =
      upper (l.map (fun p => (Fin.ofNat (n+1) p.1,p.2.val))) bits
        (fun j => (shift j).val) t i := by
  unfold qUpper upper
  induction l generalizing bits with
  | nil => simp [QCode.val]
  | cons p l ih =>
    cases bits with
    | nil => simp [QCode.val]
    | cons b bits =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldr_cons]
      unfold step at *
      rw [apply_ite QCode.val, extreme_true, QCode.val_add, QCode.val_neg, ih]
      simp only [Fin.ext_iff, sub_eq_add_neg]
      rfl

private theorem zip_prim {β γ : Type} [Primcodable β] [Primcodable γ]
    [Inhabited β] [Inhabited γ] : Primrec₂ (@List.zip β γ) := by
  have hm : Primrec (fun p : List β × List γ =>
      (List.range (min p.1.length p.2.length)).map (fun i => (p.1.getI i,p.2.getI i))) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_min.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
      ((Primrec.list_getI.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
        (Primrec.list_getI.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  refine hm.to₂.of_eq fun l s => ?_
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.length_zip] at hj
  rw [List.getElem_map, List.getElem_range, List.getElem_zip,
    List.getI_eq_getElem _ (lt_min_iff.mp hj).1, List.getI_eq_getElem _ (lt_min_iff.mp hj).2]

private theorem add_prim : Primrec₂ QCode.add := by
  have p : Primrec (fun x : QCode => x.1) := Primrec.fst
  have m : Primrec (fun x : QCode => x.2.1) := Primrec.fst.comp Primrec.snd
  have d : Primrec (fun x : QCode => x.2.2) := Primrec.snd.comp Primrec.snd
  have cross (u : QCode → ℕ) (hu : Primrec u) :
      Primrec (fun x : QCode × QCode =>
        u x.1 * (x.2.2.2 + 1) + u x.2 * (x.1.2.2 + 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (hu.comp Primrec.fst) (Primrec.succ.comp (d.comp Primrec.snd)))
      (Primrec.nat_mul.comp (hu.comp Primrec.snd) (Primrec.succ.comp (d.comp Primrec.fst)))
  have d₁ := d.comp (β := QCode) (Primrec.fst (β := QCode))
  have d₂ := d.comp (Primrec.snd (α := QCode))
  exact (cross _ p).pair ((cross _ m).pair
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp d₁ d₂) d₁) d₂))

private theorem neg_prim : Primrec QCode.neg :=
  (Primrec.fst.comp Primrec.snd).pair
    (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))

private theorem extreme_prim (b : Bool) : Primrec₂ (extreme b) := by
  cases b with
  | false =>
    change Primrec₂ (fun x y : QCode => if x.val < y.val then y else x)
    exact Primrec.ite QCode.lt_prim Primrec.snd Primrec.fst
  | true =>
    change Primrec₂ (fun x y : QCode => if x.val < y.val then x else y)
    exact Primrec.ite QCode.lt_prim Primrec.fst Primrec.snd

private theorem step_prim (b : Bool) {n i : α → ℕ} {shift : α → QCode}
    (hn : Primrec n) (hi : Primrec i) (hs : Primrec shift) :
    Primrec₂ (fun a (p : (Test × Bool) × QCode) => step b (n a) (i a) (shift a) p.1 p.2) := by
  have hp : Primrec (fun p : α × ((Test × Bool) × QCode) => p.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  exact Primrec.ite
    ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp hp)
      (Primrec.succ.comp (hn.comp Primrec.fst))) (hi.comp Primrec.fst)).and
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const b)))
    ((extreme_prim b).comp (add_prim.comp (Primrec.snd.comp hp)
      (neg_prim.comp (hs.comp Primrec.fst))) (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

private theorem fold_comp (b : Bool) {n i : α → ℕ} {l : α → List (ℕ × QCode)}
    {bits : α → List Bool} {shift base : α → QCode}
    (hn : Computable n) (hl : Computable l) (hbits : Computable bits)
    (hs : Computable shift) (hbase : Computable base) (hi : Computable i) :
    Computable fun a => ((l a).zip (bits a)).foldr (step b (n a) (i a) (shift a)) (base a) := by
  have h : Primrec (fun p : (List (Test × Bool)) × QCode × ℕ × ℕ × QCode =>
      p.1.foldr (step b p.2.2.1 p.2.2.2.1 p.2.2.2.2) p.2.1) :=
    Primrec.list_foldr Primrec.fst (Primrec.fst.comp Primrec.snd)
      (step_prim b (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact h.to_comp.comp ((zip_prim.to_comp.comp hl hbits).pair (hbase.pair (hn.pair (hi.pair hs))))

theorem qLower_comp {n t i : α → ℕ} {l : α → List (ℕ × QCode)}
    {bits : α → List Bool} {shift : α → QCode}
    (hn : Computable n) (hl : Computable l) (hbits : Computable bits)
    (hshift : Computable shift) (ht : Computable t) (hi : Computable i) :
    Computable fun a => qLower (n a) (l a) (bits a) (shift a) (t a) (i a) :=
  fold_comp false hn hl hbits hshift ((Computable.const 0).pair (ht.pair (Computable.const 0))) hi

theorem qUpper_comp {n t i : α → ℕ} {l : α → List (ℕ × QCode)}
    {bits : α → List Bool} {shift : α → QCode}
    (hn : Computable n) (hl : Computable l) (hbits : Computable bits)
    (hshift : Computable shift) (ht : Computable t) (hi : Computable i) :
    Computable fun a => qUpper (n a) (l a) (bits a) (shift a) (t a) (i a) :=
  fold_comp true hn hl hbits hshift (ht.pair (Computable.const (0,0))) hi

end Networks.ICSum
