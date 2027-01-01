import Networks.RelayModel
import Capacity.Halting
import Mathlib.Computability.Partrec

/-! Finite rational gain tables for scalar acyclic networks. -/

namespace Networks.GapAugEncode

open Capacity

/-- Level, source gain, sink gain, and incoming relay gains. -/
abbrev Row := ℕ × QCode × QCode × List QCode

/-- Relay count, direct source-to-sink gain, and relay rows. -/
abbrev Network := ℕ × QCode × List Row

def natCode (n : ℕ) : QCode := (n, 0, 0)

@[simp] theorem natCode_val (n : ℕ) : (natCode n).val = (n : ℚ) := by
  simp [natCode, QCode.val]

theorem natCode_computable : Computable natCode :=
  Computable.id.pair ((Computable.const 0).pair (Computable.const 0))

def nodeCount (d : Network) : ℕ := d.1 + 2

def rowAt (d : Network) (i : ℕ) : Row :=
  d.2.2.getD i (0, natCode 0, natCode 0, [])

def rawGain (d : Network) (i j : ℕ) : QCode :=
  (rowAt d i).2.2.2.getD j (natCode 0)

theorem nodeCount_computable : Computable nodeCount :=
  Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 2)

theorem rowAt_computable : Computable₂ rowAt :=
  Computable₂.mk ((Primrec.list_getD (0, natCode 0, natCode 0, [])).to_comp.comp
    (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)

theorem rawGain_computable :
    Computable (fun t : Network × ℕ × ℕ => rawGain t.1 t.2.1 t.2.2) := by
  have hr := rowAt_computable.comp (Computable.fst : Computable (Prod.fst : Network × ℕ × ℕ → Network))
    (Computable.fst.comp Computable.snd)
  exact (Primrec.list_getD (natCode 0)).to_comp.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hr)))
    (Computable.snd.comp Computable.snd)

/-- Read a gain code using the decoder's acyclic level test. -/
def gainAt (d : Network) (i j : ℕ) : QCode :=
  if (rowAt d j).1 < (rowAt d i).1 then rawGain d i j else natCode 0

theorem gainAt_computable :
    Computable (fun t : Network × ℕ × ℕ => gainAt t.1 t.2.1 t.2.2) := by
  have hd : Computable (Prod.fst : Network × ℕ × ℕ → Network) := Computable.fst
  have hi : Computable (fun t : Network × ℕ × ℕ => t.2.1) := Computable.fst.comp Computable.snd
  have hj : Computable (fun t : Network × ℕ × ℕ => t.2.2) := Computable.snd.comp Computable.snd
  have ht := Primrec.nat_lt.decide.to_comp.comp
    (Computable.fst.comp (rowAt_computable.comp hd hj))
    (Computable.fst.comp (rowAt_computable.comp hd hi))
  exact (Computable.cond ht rawGain_computable (Computable.const (natCode 0))).of_eq
    (fun t => by simp [gainAt, Bool.cond_eq_ite])

/-- Levels filter out back edges in a malformed input. -/
def decodeOn {ι : Type} [Fintype ι] (d : Network) (index : ι ≃ Fin d.1) :
    RelayChannel ι where
  level v := (rowAt d (index v)).1
  source v := (rowAt d (index v)).2.1.val
  sink v := (rowAt d (index v)).2.2.1.val
  gain v u := if (rowAt d (index u)).1 < (rowAt d (index v)).1
    then (rawGain d (index v) (index u)).val else 0
  acyclic := by
    intro i j h
    by_contra hn
    exact h (ite_eq_right hn)

def decode (d : Network) : RelayChannel (Fin d.1) :=
  decodeOn d (Equiv.refl _)

theorem decode_gainAt (d : Network) (i j : Fin d.1) :
    (decode d).gain i j = (gainAt d i j).val := by
  change (if (rowAt d j).1 < (rowAt d i).1 then (rawGain d i j).val else 0) = _
  unfold gainAt
  split <;> simp

theorem tabulate_computable {A B : Type} [Primcodable A] [Primcodable B]
    {n : A → ℕ} {f : A → ℕ → B} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => List.ofFn fun i : Fin (n a) => f a i.val) := by
  have step : Computable₂ (fun a : A => fun b : ℕ × List B => b.2 ++ [f a b.1]) :=
    Computable₂.mk (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec hn (Computable.const []) step).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    exact congrArg (fun l : List B => l ++ [f a k]) ih

/-- Build all gain rows from scalar random-access functions. -/
abbrev build {A : Type} (size : A → ℕ) (level : A → ℕ → ℕ)
    (source sink : A → ℕ → QCode) (gain : A → ℕ → ℕ → QCode) (a : A) : Network :=
  (size a, natCode 0, List.ofFn fun i : Fin (size a) =>
    (level a i, source a i, sink a i, List.ofFn fun j : Fin (size a) => gain a i j))

set_option maxHeartbeats 1000000 in
theorem build_computable {A : Type} [Primcodable A] {size : A → ℕ} {level : A → ℕ → ℕ}
    {source sink : A → ℕ → QCode} {gain : A → ℕ → ℕ → QCode}
    (hs : Computable size) (hl : Computable₂ level) (hx : Computable₂ source)
    (hy : Computable₂ sink) (hg : Computable fun t : A × ℕ × ℕ => gain t.1 t.2.1 t.2.2) :
    Computable (build size level source sink gain) := by
  have rows : Computable (fun p : A × ℕ =>
      List.ofFn fun j : Fin (size p.1) => gain p.1 p.2 j) :=
    tabulate_computable (f := fun (p : A × ℕ) j => gain p.1 p.2 j) (hs.comp Computable.fst)
      (Computable₂.mk (hg.comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd))))
  have row : Computable (fun p : A × ℕ =>
      (level p.1 p.2, source p.1 p.2, sink p.1 p.2,
        List.ofFn fun j : Fin (size p.1) => gain p.1 p.2 j)) := by
    change Computable (fun p : A × ℕ => level p.1 p.2) at hl
    change Computable (fun p : A × ℕ => source p.1 p.2) at hx
    change Computable (fun p : A × ℕ => sink p.1 p.2) at hy
    exact hl.pair (hx.pair (hy.pair rows))
  exact hs.pair ((Computable.const _).pair (tabulate_computable
    (f := fun a i => (level a i, source a i, sink a i,
      List.ofFn fun j : Fin (size a) => gain a i j)) hs (Computable₂.mk row)))

theorem rowAt_build {A : Type} (size : A → ℕ) (level : A → ℕ → ℕ)
    (source sink : A → ℕ → QCode) (gain : A → ℕ → ℕ → QCode)
    (a : A) (i : Fin (size a)) :
    rowAt (build size level source sink gain a) i =
      (level a i, source a i, sink a i, List.ofFn fun j : Fin (size a) => gain a i j) := by
  simp [rowAt, List.getD_eq_getElem?_getD, i.isLt]

theorem rawGain_build {A : Type} (size : A → ℕ) (level : A → ℕ → ℕ)
    (source sink : A → ℕ → QCode) (gain : A → ℕ → ℕ → QCode)
    (a : A) (i j : Fin (size a)) :
    rawGain (build size level source sink gain a) i j = gain a i j := by
  rw [rawGain, rowAt_build size level source sink gain a i]
  simp [List.getD_eq_getElem?_getD, j.isLt]

/-- Row-wise equality with an acyclic network suffices for exact decoding. -/
theorem decodeOn_build {A ι : Type} [Fintype ι] (H : RelayChannel ι)
    {size : A → ℕ} {level : A → ℕ → ℕ}
    {source sink : A → ℕ → QCode} {gain : A → ℕ → ℕ → QCode}
    (a : A) (index : ι ≃ Fin (size a))
    (hl : ∀ v, level a (index v) = H.level v)
    (hx : ∀ v, (source a (index v)).val = H.source v)
    (hy : ∀ v, (sink a (index v)).val = H.sink v)
    (hg : ∀ v u, (gain a (index v) (index u)).val = H.gain v u) :
    decodeOn (build size level source sink gain a) index = H := by
  have hrow (v : ι) := rowAt_build size level source sink gain a (index v)
  have hgain (v u : ι) := rawGain_build size level source sink gain a (index v) (index u)
  cases H with
  | mk src g snk l ac =>
    unfold decodeOn
    congr 1
    · funext v
      rw [hrow]
      exact hx v
    · funext v u
      rw [hrow u, hrow v, hgain]
      change (if level a (index u) < level a (index v) then _ else _) = _
      rw [hl u, hl v]
      split
      · exact hg v u
      · exact (not_not.mp (mt (ac v u) (by assumption))).symm
    · funext v
      rw [hrow]
      exact hy v
    · funext v
      rw [hrow]
      exact hl v

end Networks.GapAugEncode
