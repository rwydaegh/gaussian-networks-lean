import Networks.EnumSyntaxBase
import Mathlib.Algebra.BigOperators.Fin

/-! Primitive recursion for bounded quantification and exact rational sums. -/

noncomputable section
namespace Networks.Enum.Table

open Capacity

def allFin (k : ℕ) (p : ℕ → Prop) : Prop := ∀ j : Fin k, p j.val
def exFin (k : ℕ) (p : ℕ → Prop) : Prop := ∃ j : Fin k, p j.val

variable {α : Type} [Primcodable α]

theorem allFin_prim {k : α → ℕ} {p : α → ℕ → Prop} (hk : Primrec k)
    (hp : PrimrecPred (fun z : α × ℕ => p z.1 z.2)) :
    PrimrecPred (fun x => allFin (k x) (p x)) := by
  have hr : PrimrecRel (fun i x => p x i) := (PrimrecPred.primrecRel hp).swap
  refine ((PrimrecRel.forall_mem_list hr).comp (Primrec.list_range.comp hk) Primrec.id).of_eq fun x => ?_
  simp only [List.mem_range, id_eq]
  exact ⟨fun h j => h j j.isLt, fun h i hi => h ⟨i,hi⟩⟩

theorem exFin_prim {k : α → ℕ} {p : α → ℕ → Prop} (hk : Primrec k)
    (hp : PrimrecPred (fun z : α × ℕ => p z.1 z.2)) :
    PrimrecPred (fun x => exFin (k x) (p x)) := by
  have hr : PrimrecRel (fun i x => p x i) := (PrimrecPred.primrecRel hp).swap
  refine ((PrimrecRel.exists_mem_list hr).comp (Primrec.list_range.comp hk) Primrec.id).of_eq fun x => ?_
  simp only [List.mem_range, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i,hi⟩, h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, i.isLt, h⟩

theorem imp_prim {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

private theorem add_prim : Primrec₂ QCode.add := by
  have a : Primrec (fun u : QCode × QCode => u.1.1) := Primrec.fst.comp Primrec.fst
  have b : Primrec (fun u : QCode × QCode => u.2.1) := Primrec.fst.comp Primrec.snd
  have c : Primrec (fun u : QCode × QCode => u.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have d : Primrec (fun u : QCode × QCode => u.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have e : Primrec (fun u : QCode × QCode => u.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have f : Primrec (fun u : QCode × QCode => u.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have g := Primrec.succ.comp e
  have h := Primrec.succ.comp f
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp a h) (Primrec.nat_mul.comp b g)).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp c h) (Primrec.nat_mul.comp d g)).pair
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp e f) e) f))

private theorem mul_prim : Primrec₂ QCode.mul := by
  have a : Primrec (fun u : QCode × QCode => u.1.1) := Primrec.fst.comp Primrec.fst
  have b : Primrec (fun u : QCode × QCode => u.2.1) := Primrec.fst.comp Primrec.snd
  have c : Primrec (fun u : QCode × QCode => u.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have d : Primrec (fun u : QCode × QCode => u.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have e : Primrec (fun u : QCode × QCode => u.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have f : Primrec (fun u : QCode × QCode => u.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp a b) (Primrec.nat_mul.comp c d)).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp a d) (Primrec.nat_mul.comp c b)).pair
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp e f) e) f))

/-- The function admits a primitive recursive rational code, with arbitrary denominator. -/
def RatPrim (f : α → ℚ) : Prop :=
  ∃ q : α → QCode, Primrec q ∧ ∀ x, (q x).val = f x

namespace RatPrim
variable {f g : α → ℚ}

theorem val {q : α → QCode} (hq : Primrec q) :
    RatPrim (fun x => (q x).val) := ⟨q,hq,fun _ => rfl⟩

theorem nat {k : α → ℕ} (hk : Primrec k) :
    RatPrim (fun x => (k x : ℚ)) :=
  ⟨fun x => (k x,0,0), hk.pair (Primrec.const (0,0)), fun x => by simp [QCode.val]⟩

theorem add (hf : RatPrim f) (hg : RatPrim g) :
    RatPrim (fun x => f x + g x) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  exact ⟨_, add_prim.comp ha hb, fun x => by simp only [QCode.val_add, ea, eb]⟩

theorem mul (hf : RatPrim f) (hg : RatPrim g) :
    RatPrim (fun x => f x * g x) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  exact ⟨_, mul_prim.comp ha hb, fun x => by simp only [QCode.val_mul, ea, eb]⟩

theorem sq (hf : RatPrim f) :
    RatPrim (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem le (hf : RatPrim f) (hg : RatPrim g) :
    PrimrecPred (fun x => f x ≤ g x) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  exact (QCode.lt_prim.comp hb ha).not.of_eq fun x => by simp only [ea, eb, not_lt]

theorem eq (hf : RatPrim f) (hg : RatPrim g) :
    PrimrecPred (fun x => f x = g x) :=
  ((hf.le hg).and (hg.le hf)).of_eq fun _ => le_antisymm_iff.symm

private def sumCode (k : ℕ) (q : ℕ → QCode) : QCode :=
  Nat.rec (motive := fun _ => QCode) (0,0,0) (fun j s => QCode.add s (q j)) k

private theorem sumCode_val (k : ℕ) (q : ℕ → QCode) :
    (sumCode k q).val = ∑ j : Fin k, (q j.val).val := by
  induction k with
  | zero => simp [sumCode, QCode.val]
  | succ k ih =>
    change (QCode.add (sumCode k q) (q k)).val = _
    rw [QCode.val_add, ih, Fin.sum_univ_castSucc]
    rfl

theorem sum {k : α → ℕ} {v : α → ℕ → ℚ} (hk : Primrec k)
    (hv : RatPrim (fun z : α × ℕ => v z.1 z.2)) :
    RatPrim (fun x => ∑ j : Fin (k x), v x j.val) := by
  obtain ⟨q, hq, eq⟩ := hv
  refine ⟨fun x => sumCode (k x) (fun j => q (x,j)), ?_, fun x => ?_⟩
  · exact Primrec.nat_rec' (h := fun a p => QCode.add p.2 (q (a,p.1))) hk
      (Primrec.const (0,0,0)) (add_prim.comp (Primrec.snd.comp Primrec.snd)
        (hq.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))).to₂
  · simp only [sumCode_val, eq]

end RatPrim
end Networks.Enum.Table
