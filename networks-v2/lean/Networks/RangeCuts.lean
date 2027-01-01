import Networks.RangeRational
import Networks.RangeRec
import Networks.Digits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Uniform rational cuts for real-valued functions on coded inputs. -/

namespace Networks.Range

open Capacity
open scoped BigOperators

/-- The strict lower cut, semidecidable uniformly in the input and threshold. -/
def LowerName {α : Type} [Primcodable α] (f : α → ℝ) : Prop :=
  REPred (fun p : α × QCode => (p.2.val : ℝ) < f p.1)

/-- The strict upper cut, semidecidable uniformly in the input and threshold. -/
def UpperName {α : Type} [Primcodable α] (f : α → ℝ) : Prop :=
  REPred (fun p : α × QCode => f p.1 < (p.2.val : ℝ))

structure Effective {α : Type} [Primcodable α] (f : α → ℝ) : Prop where
  lower : LowerName f
  upper : UpperName f

variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem re_lt_code {a b : α → QCode} (ha : Computable a) (hb : Computable b) :
    REPred (fun p => ((a p).val : ℝ) < (b p).val) :=
  (QCode.lt_comp.comp ha hb).computablePred.to_re.of_eq fun p =>
    (Rat.cast_lt (K := ℝ) (p := (a p).val) (q := (b p).val)).symm

private theorem re_le_code {a b : α → QCode} (ha : Computable a) (hb : Computable b) :
    REPred (fun p => ((a p).val : ℝ) ≤ (b p).val) :=
  (QCode.le_comp.comp ha hb).computablePred.to_re.of_eq fun p =>
    (Rat.cast_le (K := ℝ) (p := (a p).val) (q := (b p).val)).symm

private theorem exists_code_btwn {x y : ℝ} (h : x < y) :
    ∃ q : QCode, x < (q.val : ℝ) ∧ (q.val : ℝ) < y := by
  obtain ⟨q, hq⟩ := exists_rat_btwn h
  obtain ⟨c, rfl⟩ := QCode.surjective_val q
  exact ⟨c, hq⟩

private theorem lower_preimage {f : α → ℝ} (hf : LowerName f)
    {k : β → α} {q : β → QCode} (hk : Computable k) (hq : Computable q) :
    REPred (fun p => ((q p).val : ℝ) < f (k p)) :=
  re_comp (P := fun p : α × QCode => (p.2.val : ℝ) < f p.1)
    (f := fun p : β => (k p, q p)) hf (hk.pair hq)

private theorem upper_preimage {f : α → ℝ} (hf : UpperName f)
    {k : β → α} {q : β → QCode} (hk : Computable k) (hq : Computable q) :
    REPred (fun p => f (k p) < ((q p).val : ℝ)) :=
  re_comp (P := fun p : α × QCode => f p.1 < (p.2.val : ℝ))
    (f := fun p : β => (k p, q p)) hf (hk.pair hq)

private theorem lower_neg {f : α → ℝ} (hf : UpperName f) :
    LowerName (fun a => -f a) := by
  change REPred (fun p : α × QCode => (p.2.val : ℝ) < -f p.1)
  have h := upper_preimage hf (k := fun p : α × QCode => p.1)
    Computable.fst (QCode.neg_comp.comp Computable.snd)
  refine h.of_eq fun p => ?_
  rw [QCode.val_neg, Rat.cast_neg]
  constructor <;> intro hp <;> linarith

private theorem upper_from_lower_neg {f : α → ℝ} (hf : LowerName (fun a => -f a)) :
    UpperName f := by
  change REPred (fun p : α × QCode => f p.1 < (p.2.val : ℝ))
  have h := lower_preimage hf (k := fun p : α × QCode => p.1)
    Computable.fst (QCode.neg_comp.comp Computable.snd)
  refine h.of_eq fun p => ?_
  rw [QCode.val_neg, Rat.cast_neg]
  constructor <;> intro hp <;> linarith

private theorem lower_add {f g : α → ℝ} (hf : LowerName f) (hg : LowerName g) :
    LowerName (fun a => f a + g a) := by
  unfold LowerName
  let shift (p : (α × QCode) × QCode) := QCode.add p.1.2 (QCode.neg p.2)
  have hshift : Computable shift :=
    QCode.add_comp.comp (Computable.snd.comp Computable.fst)
      (QCode.neg_comp.comp Computable.snd)
  have hinput : Computable (fun p : (α × QCode) × QCode => p.1.1) :=
    Computable.fst.comp Computable.fst
  have h₁ := lower_preimage hf hinput Computable.snd
  have h₂ := lower_preimage hg hinput hshift
  let R (p : α × QCode) (q : QCode) := (q.val : ℝ) < f p.1 ∧
    ((shift (p, q)).val : ℝ) < g p.1
  refine (re_exists (R := R) (re_and h₁ h₂)).of_eq fun p => ?_
  simp only [R, shift, QCode.val_add, QCode.val_neg, Rat.cast_add, Rat.cast_neg]
  constructor
  · rintro ⟨q, hq, hgq⟩
    linarith
  · intro hp
    obtain ⟨q, hq, hq'⟩ := exists_code_btwn
      (show (p.2.val : ℝ) - g p.1 < f p.1 by linarith)
    exact ⟨q, hq', by linarith⟩

private theorem lower_mulQR {f g : α → ℝ} (hf : Effective f) (hg : QR g) :
    LowerName (fun a => g a * f a) := by
  obtain ⟨c, hc, hval⟩ := hg
  let zero : QCode := (0, 0, 0)
  have hz : (zero.val : ℝ) = 0 := by norm_num [zero, QCode.val]
  have hc' : Computable (fun p : α × QCode => c p.1) := hc.comp Computable.fst
  let threshold (p : α × QCode) := QCode.div p.2 (c p.1)
  have hthreshold : Computable threshold := QCode.div_comp.comp Computable.snd hc'
  have hpos := re_lt_code (Computable.const zero) hc'
  have hneg := re_lt_code hc' (Computable.const zero)
  have hzero := re_and (re_le_code (Computable.const zero) hc')
    (re_le_code hc' (Computable.const zero))
  have hbelow := lower_preimage hf.lower Computable.fst hthreshold
  have habove := upper_preimage hf.upper Computable.fst hthreshold
  have hzeroBelow := re_lt_code (Computable.snd : Computable (fun p : α × QCode => p.2))
    (Computable.const zero)
  change REPred (fun p : α × QCode => (p.2.val : ℝ) < g p.1 * f p.1)
  refine (re_or (re_and hpos hbelow) (re_or (re_and hneg habove)
    (re_and hzero hzeroBelow))).of_eq fun p => ?_
  simp only [threshold, QCode.val_div, Rat.cast_div, hz, hval]
  constructor
  · rintro (⟨hcPos, h⟩ | ⟨hcNeg, h⟩ | ⟨⟨hc₁, hc₂⟩, h⟩)
    · exact (div_lt_iff₀' hcPos).mp h
    · exact (lt_div_iff_of_neg' hcNeg).mp h
    · rwa [le_antisymm hc₂ hc₁, zero_mul]
  · intro hp
    rcases lt_trichotomy (g p.1) 0 with hcNeg | hc₀ | hcPos
    · exact Or.inr (Or.inl ⟨hcNeg, (lt_div_iff_of_neg' hcNeg).mpr hp⟩)
    · exact Or.inr (Or.inr ⟨⟨hc₀.ge, hc₀.le⟩, by simpa [hc₀] using hp⟩)
    · exact Or.inl ⟨hcPos, (div_lt_iff₀' hcPos).mpr hp⟩

namespace Effective

variable {f g : α → ℝ}

theorem congr (hf : Effective f) (h : ∀ a, f a = g a) : Effective g :=
  (funext h : f = g) ▸ hf

theorem comp {k : β → α} (hf : Effective f) (hk : Computable k) :
    Effective (fun b => f (k b)) := by
  have hinput : Computable (fun p : β × QCode => k p.1) := hk.comp Computable.fst
  exact ⟨lower_preimage hf.lower hinput Computable.snd,
    upper_preimage hf.upper hinput Computable.snd⟩

theorem neg (hf : Effective f) : Effective (fun a => -f a) := by
  refine ⟨lower_neg hf.upper, upper_from_lower_neg ?_⟩
  simpa only [neg_neg] using hf.lower

theorem add (hf : Effective f) (hg : Effective g) : Effective (fun a => f a + g a) := by
  refine ⟨lower_add hf.lower hg.lower, upper_from_lower_neg ?_⟩
  simpa only [neg_add] using lower_add hf.neg.lower hg.neg.lower

theorem sub (hf : Effective f) (hg : Effective g) : Effective (fun a => f a - g a) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Multiplication by a signed rational function with computable rational codes. -/
theorem mulQR (hf : Effective f) (hg : QR g) : Effective (fun a => g a * f a) := by
  refine ⟨lower_mulQR hf hg, upper_from_lower_neg ?_⟩
  simpa only [mul_neg] using lower_mulQR hf.neg hg

/-- A rational threshold lying strictly between the two values witnesses strict order. -/
theorem lt (hf : Effective f) (hg : Effective g) : REPred (fun a => f a < g a) := by
  have hl := hg.lower
  have hu := hf.upper
  unfold LowerName at hl
  unfold UpperName at hu
  let R (a : α) (q : QCode) := f a < (q.val : ℝ) ∧ (q.val : ℝ) < g a
  exact (re_exists (R := R) (re_and hu hl)).of_eq fun _ =>
    ⟨fun ⟨_, h₁, h₂⟩ => h₁.trans h₂, exists_code_btwn⟩

theorem abs_lt (hf : Effective f) (hg : Effective g) : REPred (fun a => |f a| < g a) := by
  refine (re_and (hf.neg.lt hg) (hf.lt hg)).of_eq fun a => ?_
  rw [_root_.abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, h₂⟩

theorem ofQR (hf : QR f) : Effective f := by
  obtain ⟨c, hc, hval⟩ := hf
  have hc' : Computable (fun p : α × QCode => c p.1) := hc.comp Computable.fst
  exact ⟨(re_lt_code Computable.snd hc').of_eq (fun p => by simp only [hval]),
    (re_lt_code hc' Computable.snd).of_eq (fun p => by simp only [hval])⟩

theorem sum_fin {n : ℕ} {F : Fin n → α → ℝ} (hF : ∀ i, Effective (F i)) :
    Effective (fun a => ∑ i, F i a) := by
  induction n with
  | zero =>
    simpa only [Fin.sum_univ_zero, Rat.cast_zero] using
      (ofQR (QR.const (0 : ℚ)) : Effective (fun _ : α => ((0 : ℚ) : ℝ)))
  | succ n ih =>
    simpa only [Fin.sum_univ_succ] using (hF 0).add (ih (fun i => hF i.succ))

end Effective

private theorem lower_const {x : ℝ} (hx : IsComputableReal x) : LowerName (fun _ : α => x) := by
  obtain ⟨q, hq, hacc⟩ := hx
  have hhalf : QR (fun _ : ℕ => (1 / 2 : ℝ)) :=
    (QR.const (α := ℕ) (1 / 2 : ℚ)).congr (fun _ => by norm_num)
  obtain ⟨error, herror, herrorVal⟩ := hhalf.natPow Computable.id
  let lower (n : ℕ) : QCode := QCode.add (q n) (QCode.neg (error n))
  have hlower : Computable lower := QCode.add_comp.comp hq (QCode.neg_comp.comp herror)
  have htest : REPred (fun p : (α × QCode) × ℕ => (p.1.2.val : ℝ) < (lower p.2).val) :=
    re_lt_code (Computable.snd.comp Computable.fst) (hlower.comp Computable.snd)
  change REPred (fun p : α × QCode => (p.2.val : ℝ) < x)
  refine (re_exists (R := fun p n => (p.2.val : ℝ) < (lower n).val) htest).of_eq fun p => ?_
  simp only [lower, QCode.val_add, QCode.val_neg, Rat.cast_add, Rat.cast_neg, herrorVal, id_eq]
  constructor
  · rintro ⟨n, hn⟩
    linarith [(abs_le.mp (hacc n)).2]
  · intro hp
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (show 0 < (x - (p.2.val : ℝ)) / 2 by linarith) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by linarith [(abs_le.mp (hacc n)).1]⟩

/-- A fixed real with a computable Cauchy name gives a uniform cut on any coded input. -/
theorem Effective.const {x : ℝ} (hx : IsComputableReal x) : Effective (fun _ : α => x) := by
  refine ⟨lower_const hx, upper_from_lower_neg (lower_const ?_)⟩
  obtain ⟨q, hq, hacc⟩ := hx
  refine ⟨fun n => QCode.neg (q n), QCode.neg_comp.comp hq, fun n => ?_⟩
  rw [QCode.val_neg, Rat.cast_neg, show -((q n).val : ℝ) - -x = -(((q n).val : ℝ) - x) by ring,
    abs_neg]
  exact hacc n

end Networks.Range
