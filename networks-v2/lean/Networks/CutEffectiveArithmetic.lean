import Networks.CutIndex
import Networks.GapAugEncodeCodec
import Networks.GapScale
import Mathlib.Data.Rat.Floor

/-! Computable integer bounds for the rational gain tables and cut values. -/

namespace Networks.CutEffective

open Capacity GapAugEncode

/-- The natural ceiling, using the positive part of the signed numerator. -/
def codeCeil (q : QCode) : ℕ :=
  (q.1 - q.2.1 + q.2.2) / (q.2.2 + 1)

theorem codeCeil_computable : Computable codeCeil := by
  have hp : Computable (fun q : QCode => q.1) := Computable.fst
  have hn : Computable (fun q : QCode => q.2.1) := Computable.fst.comp Computable.snd
  have hd : Computable (fun q : QCode => q.2.2) := Computable.snd.comp Computable.snd
  exact Primrec.nat_div.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_sub.to_comp.comp hp hn) hd)
    (Computable.succ.comp hd)

@[simp] theorem codeCeil_spec (q : QCode) : codeCeil q = ⌈q.val⌉₊ := by
  have h (k : ℕ) : codeCeil q ≤ k ↔ q.val ≤ (k : ℚ) := by
    unfold codeCeil QCode.val
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    have hcast : ((k * (q.2.2 + 1) + q.2.1 : ℕ) : ℚ) =
        (k : ℚ) * ((q.2.2 : ℚ) + 1) + q.2.1 := by push_cast; rfl
    rw [div_le_iff₀ (by positivity), sub_le_iff_le_add, ← hcast, Nat.cast_le]
    omega
  exact le_antisymm ((h _).mpr (Nat.le_ceil _)) (Nat.ceil_le.mpr ((h _).mp le_rfl))

theorem clog_computable : Computable (Nat.clog 2) := by
  let p (x k : ℕ) := decide (x ≤ 2 ^ k)
  have hpow : Primrec (fun v : ℕ × ℕ => 2 ^ v.2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.snd
  have hp : Primrec₂ p := (Primrec.nat_le.comp Primrec.fst hpow).decide
  refine (Partrec.rfind hp.to_comp.partrec₂).of_eq_tot ?_
  intro x
  apply Nat.mem_rfind.2
  constructor
  · simp [p, Nat.le_pow_clog (by decide : 1 < 2)]
  · intro j hj
    simp [p, not_le.mpr ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hj)]

private def negCode (q : QCode) : QCode := (q.2.1, q.1, q.2.2)

private theorem negCode_val (q : QCode) : (negCode q).val = -q.val := by
  simp only [negCode, QCode.val, ← neg_div, neg_sub]

private def absCeil (q : QCode) : ℕ := max (codeCeil q) (codeCeil (negCode q))

private theorem absCeil_computable : Computable absCeil := by
  have hneg : Computable negCode :=
    (Computable.fst.comp Computable.snd).pair
      (Computable.fst.pair (Computable.snd.comp Computable.snd))
  exact Primrec.nat_max.to_comp.comp codeCeil_computable (codeCeil_computable.comp hneg)

private theorem absCeil_le (q : QCode) (G : ℕ) : absCeil q ≤ G ↔ |q.val| ≤ (G : ℚ) := by
  simp only [absCeil, max_le_iff, codeCeil_spec, Nat.ceil_le, negCode_val, abs_le]
  constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩

private def maxOver {A : Type} (f : A → ℕ → ℕ) (a : A) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (maxOver f a k) (f a k)

private theorem maxOver_computable {A : Type} [Primcodable A] {f : A → ℕ → ℕ}
    (hf : Computable₂ f) : Computable₂ (maxOver f) := by
  have step : Computable₂ (fun p : A × ℕ => fun s : ℕ × ℕ => max s.2 (f p.1 s.1)) :=
    Computable₂.mk (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  refine Computable₂.mk ((Computable.nat_rec Computable.snd (Computable.const 0) step).of_eq
    fun p => ?_)
  induction p.2 with
  | zero => rfl
  | succ k ih => exact congrArg (fun x => max x (f p.1 k)) ih

private theorem maxOver_le {A : Type} (f : A → ℕ → ℕ) (a : A) (n G : ℕ) :
    maxOver f a n ≤ G ↔ ∀ i < n, f a i ≤ G := by
  induction n with
  | zero => simp [maxOver]
  | succ k ih =>
    rw [maxOver, max_le_iff, ih]
    constructor
    · rintro ⟨hl, hr⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hl i hlt
      · exact hr
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (Nat.lt_succ_self k)⟩

private def incomingCeil (p : Network × ℕ) (j : ℕ) : ℕ :=
  absCeil (gainAt p.1 p.2 j)

set_option maxHeartbeats 1000000 in
private theorem incomingCeil_computable : Computable₂ incomingCeil := by
  have hp : Computable (Prod.fst : (Network × ℕ) × ℕ → Network × ℕ) := Computable.fst
  have hd : Computable (fun p : (Network × ℕ) × ℕ => p.1.1) := Computable.fst.comp hp
  have hi : Computable (fun p : (Network × ℕ) × ℕ => p.1.2) := Computable.snd.comp hp
  have hj : Computable (Prod.snd : (Network × ℕ) × ℕ → ℕ) := Computable.snd
  have harg : Computable (fun p : (Network × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) :=
    hd.pair (hi.pair hj)
  have hg := gainAt_computable.comp harg
  have ha := absCeil_computable.comp hg
  exact Computable₂.mk (ha.of_eq fun _ => rfl)

private def relayCeil (d : Network) (i : ℕ) : ℕ :=
  max (max (absCeil (rowAt d i).2.1) (absCeil (rowAt d i).2.2.1))
    (maxOver incomingCeil (d, i) d.1)

private theorem relayCeil_computable : Computable₂ relayCeil := by
  have hr : Computable (fun p : Network × ℕ => rowAt p.1 p.2) := rowAt_computable
  have hs := absCeil_computable.comp (Computable.fst.comp (Computable.snd.comp hr))
  have ht := absCeil_computable.comp
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hr)))
  exact Computable₂.mk (Primrec.nat_max.to_comp.comp (Primrec.nat_max.to_comp.comp hs ht)
    ((maxOver_computable incomingCeil_computable).comp Computable.id
      (Computable.fst.comp Computable.fst)))

/-- The least natural number bounding the absolute value of every decoded gain. -/
def gainCeiling (d : Network) : ℕ :=
  max (absCeil d.2.1) (maxOver relayCeil d d.1)

theorem gainCeiling_computable : Computable gainCeiling :=
  Primrec.nat_max.to_comp.comp
    (absCeil_computable.comp (Computable.fst.comp Computable.snd))
    ((maxOver_computable relayCeil_computable).comp Computable.id Computable.fst)

theorem gainCeiling_le (d : Network) (G : ℕ) :
    gainCeiling d ≤ G ↔ ((decode d).withDirect d.2.1.val).gainBound G := by
  simp only [gainCeiling, relayCeil, max_le_iff, maxOver_le, absCeil_le, incomingCeil,
    FullRelayChannel.gainBound, CutIndex.gainBound, RelayChannel.withDirect]
  constructor
  · rintro ⟨hd, hr⟩
    refine ⟨hd, fun i => (hr i i.isLt).1.1, fun i => (hr i i.isLt).1.2, ?_⟩
    intro i j
    rw [decode_gainAt]
    exact (hr i i.isLt).2 j j.isLt
  · rintro ⟨hd, hs, ht, hg⟩
    refine ⟨hd, fun i hi => ⟨⟨hs ⟨i, hi⟩, ht ⟨i, hi⟩⟩, ?_⟩⟩
    intro j hj
    simpa only [decode_gainAt] using hg ⟨i, hi⟩ ⟨j, hj⟩

theorem gainCeiling_spec (d : Network) :
    ((decode d).withDirect d.2.1.val).gainBound (gainCeiling d) :=
  (gainCeiling_le d _).mp le_rfl

end Networks.CutEffective
