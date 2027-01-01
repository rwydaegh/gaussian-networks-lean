import Capacity.ChannelCode
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Lemmas

/-! Exact rational evaluation of functions with real-valued specifications. -/

private theorem computable_ite {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : Computable (fun a => decide (p a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) := by
  refine (hp.cond hf hg).of_eq fun a => ?_
  by_cases h : p a <;> simp [h]

namespace Capacity.QCode

/-- Swap the positive and negative parts of the numerator. -/
def neg (a : QCode) : QCode :=
  (a.2.1, a.1, a.2.2)

theorem neg_comp : Computable neg :=
  (Computable.fst.comp Computable.snd).pair
    (Computable.fst.pair (Computable.snd.comp Computable.snd))

@[simp] theorem val_neg (a : QCode) : (neg a).val = -a.val := by
  simp only [neg, val]
  rw [← neg_div, neg_sub]

/-- Exchange numerator magnitude and denominator, retaining the sign.
The inverse of zero has code `(0, 0, 0)`. -/
def inv (a : QCode) : QCode :=
  if a.1 = a.2.1 then (0, 0, 0)
  else if a.2.1 < a.1 then (a.2.2 + 1, 0, a.1 - a.2.1 - 1)
  else (0, a.2.2 + 1, a.2.1 - a.1 - 1)

theorem inv_comp : Computable inv := by
  have hp : Computable (fun a : QCode => a.1) := Computable.fst
  have hn : Computable (fun a : QCode => a.2.1) := Computable.fst.comp Computable.snd
  have hd : Computable (fun a : QCode => a.2.2 + 1) :=
    Computable.succ.comp (Computable.snd.comp Computable.snd)
  have hpos : Computable (fun a : QCode => a.1 - a.2.1) :=
    Primrec.nat_sub.to_comp.comp hp hn
  have hneg : Computable (fun a : QCode => a.2.1 - a.1) :=
    Primrec.nat_sub.to_comp.comp hn hp
  exact computable_ite (Primrec.eq.decide.to_comp.comp hp hn) (Computable.const _)
    (computable_ite (Primrec.nat_lt.decide.to_comp.comp hn hp)
      (hd.pair ((Computable.const 0).pair
        (Computable.pred.comp hpos)))
      ((Computable.const 0).pair (hd.pair
        (Computable.pred.comp hneg))))

@[simp] theorem val_inv (a : QCode) : (inv a).val = a.val⁻¹ := by
  rcases lt_trichotomy a.2.1 a.1 with h | h | h
  · have hden : a.1 - a.2.1 - 1 + 1 = a.1 - a.2.1 := by omega
    simp only [inv, h.ne', ite_false, h, ite_true, val, Nat.cast_zero, sub_zero, inv_div,
      ← Nat.cast_add_one, hden, Nat.cast_sub h.le]
  · have he : a.1 = a.2.1 := h.symm
    simp [inv, val, he]
  · have hden : a.2.1 - a.1 - 1 + 1 = a.2.1 - a.1 := by omega
    simp only [inv, h.ne, ite_false, not_lt_of_gt h, val, Nat.cast_zero, zero_sub, inv_div,
      ← Nat.cast_add_one, hden, Nat.cast_sub h.le, neg_div]
    rw [← div_neg, neg_sub]

/-- Total division in the signed-fraction representation. -/
def div (a b : QCode) : QCode :=
  mul a (inv b)

theorem div_comp : Computable₂ div :=
  Computable₂.mk (mul_comp.comp Computable.fst (inv_comp.comp Computable.snd))

@[simp] theorem val_div (a b : QCode) : (div a b).val = a.val / b.val := by
  simp only [div, val_mul, val_inv, div_eq_mul_inv]

theorem le_comp : Computable₂ (fun a b : QCode => decide (a.val ≤ b.val)) := by
  refine Computable₂.mk ((Primrec.not.to_comp.comp
    (lt_comp.comp Computable.snd Computable.fst)).of_eq fun a => ?_)
  by_cases h : a.1.val ≤ a.2.val <;> simp [h, not_lt.mpr, lt_of_not_ge]

end Capacity.QCode

namespace Networks.Range

open Capacity

/-- A function admits exact evaluation by a total program returning a rational code. -/
def QR {α : Type} [Primcodable α] (f : α → ℝ) : Prop :=
  ∃ q : α → QCode, Computable q ∧ ∀ a, ((q a).val : ℝ) = f a

namespace QR

variable {α β : Type} [Primcodable α] [Primcodable β]
  {f g : α → ℝ} {q : α → QCode} {n : α → ℕ}

theorem code (hq : Computable q) : QR (fun a => ((q a).val : ℝ)) :=
  ⟨q, hq, fun _ => rfl⟩

theorem congr (hf : QR f) (h : ∀ a, f a = g a) : QR g := by
  obtain ⟨q, hq, heq⟩ := hf
  exact ⟨q, hq, fun a => (heq a).trans (h a)⟩

theorem comp (hf : QR f) {i : β → α} (hi : Computable i) : QR (fun b => f (i b)) := by
  obtain ⟨q, hq, heq⟩ := hf
  exact ⟨fun b => q (i b), hq.comp hi, fun b => heq (i b)⟩

theorem const (x : ℚ) : QR (fun _ : α => (x : ℝ)) := by
  exact (code (Computable.const (QCode.ofRat x))).congr fun _ => by rw [QCode.val_ofRat]

theorem natCast (hn : Computable n) : QR (fun a => (n a : ℝ)) := by
  have hq : Computable (fun a => (n a, 0, 0)) :=
    hn.pair ((Computable.const 0).pair (Computable.const 0))
  exact (code hq).congr fun a => by simp [QCode.val]

theorem add (hf : QR f) (hg : QR g) : QR (fun a => f a + g a) := by
  obtain ⟨q, hq, hqval⟩ := hf
  obtain ⟨r, hr, hrval⟩ := hg
  exact ⟨fun a => QCode.add (q a) (r a), QCode.add_comp.comp hq hr,
    fun a => by rw [QCode.val_add, Rat.cast_add, hqval, hrval]⟩

theorem mul (hf : QR f) (hg : QR g) : QR (fun a => f a * g a) := by
  obtain ⟨q, hq, hqval⟩ := hf
  obtain ⟨r, hr, hrval⟩ := hg
  exact ⟨fun a => QCode.mul (q a) (r a), QCode.mul_comp.comp hq hr,
    fun a => by rw [QCode.val_mul, Rat.cast_mul, hqval, hrval]⟩

theorem neg (hf : QR f) : QR (fun a => -f a) := by
  obtain ⟨q, hq, hqval⟩ := hf
  exact ⟨fun a => QCode.neg (q a), QCode.neg_comp.comp hq,
    fun a => by rw [QCode.val_neg, Rat.cast_neg, hqval]⟩

theorem sub (hf : QR f) (hg : QR g) : QR (fun a => f a - g a) :=
  (hf.add hg.neg).congr fun a => (sub_eq_add_neg (f a) (g a)).symm

theorem div (hf : QR f) (hg : QR g) : QR (fun a => f a / g a) := by
  obtain ⟨q, hq, hqval⟩ := hf
  obtain ⟨r, hr, hrval⟩ := hg
  exact ⟨fun a => QCode.div (q a) (r a), QCode.div_comp.comp hq hr,
    fun a => by rw [QCode.val_div, Rat.cast_div, hqval, hrval]⟩

theorem natPow (hf : QR f) (hn : Computable n) : QR (fun a => f a ^ n a) := by
  obtain ⟨q, hq, hqval⟩ := hf
  have step : Computable₂ (fun a : α => fun s : ℕ × QCode => QCode.mul s.2 (q a)) :=
    Computable₂.mk (QCode.mul_comp.comp (Computable.snd.comp Computable.snd)
      (hq.comp Computable.fst))
  let power (a : α) (k : ℕ) : QCode :=
    Nat.rec (1, 0, 0) (fun _ r => QCode.mul r (q a)) k
  have power_val (a : α) (k : ℕ) : ((power a k).val : ℝ) = f a ^ k := by
    induction k with
    | zero => norm_num [power, QCode.val]
    | succ k ih =>
      change ((QCode.mul (power a k) (q a)).val : ℝ) = f a ^ (k + 1)
      rw [QCode.val_mul, Rat.cast_mul, ih, hqval, pow_succ]
  exact ⟨fun a => power a (n a), Computable.nat_rec hn (Computable.const (1, 0, 0)) step,
    fun a => power_val a (n a)⟩

theorem pow (hf : QR f) (k : ℕ) : QR (fun a => f a ^ k) :=
  hf.natPow (Computable.const k)

theorem lt (hf : QR f) (hg : QR g) : Computable (fun a => decide (f a < g a)) := by
  obtain ⟨q, hq, hqval⟩ := hf
  obtain ⟨r, hr, hrval⟩ := hg
  refine (QCode.lt_comp.comp hq hr).of_eq fun a => ?_
  apply decide_eq_decide.mpr
  rw [← hqval a, ← hrval a, Rat.cast_lt]

theorem ite {p : α → Prop} [DecidablePred p]
    (hp : Computable (fun a => decide (p a))) (hf : QR f) (hg : QR g) :
    QR (fun a => if p a then f a else g a) := by
  obtain ⟨q, hq, hqval⟩ := hf
  obtain ⟨r, hr, hrval⟩ := hg
  refine ⟨fun a => if p a then q a else r a, computable_ite hp hq hr, fun a => ?_⟩
  by_cases h : p a <;> simp [h, hqval, hrval]

theorem min (hf : QR f) (hg : QR g) : QR (fun a => min (f a) (g a)) :=
  (ite (hf.lt hg) hf hg).congr fun a => by
    by_cases h : f a < g a
    · simp [h, min_eq_left h.le]
    · simp [h, min_eq_right (not_lt.mp h)]

theorem max (hf : QR f) (hg : QR g) : QR (fun a => max (f a) (g a)) :=
  (ite (hf.lt hg) hg hf).congr fun a => by
    by_cases h : f a < g a
    · simp [h, max_eq_right h.le]
    · simp [h, max_eq_left (not_lt.mp h)]

theorem sum {ι : Type} {f : α → ι → ℝ} (s : Finset ι)
    (hf : ∀ i ∈ s, QR (fun a => f a i)) : QR (fun a => ∑ i ∈ s, f a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun _ => by simp
  | insert i s hi ih =>
    have hhead := hf i (Finset.mem_insert_self i s)
    have htail := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact (hhead.add htail).congr fun _ => (Finset.sum_insert hi).symm

theorem sum8 {f : α → Fin 8 → ℝ} (hf : ∀ i, QR (fun a => f a i)) :
    QR (fun a => ∑ i, f a i) :=
  sum Finset.univ (fun i _ => hf i)

end QR
end Networks.Range
