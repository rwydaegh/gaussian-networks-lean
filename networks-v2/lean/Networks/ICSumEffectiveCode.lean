import Networks.ICSumTableLawRaw
import Networks.ICSumTableLaw
import Networks.ICSumEffectiveArithPi

/-! The finite alphabet sizes, transmitted words, energy tests and noiseless
signals of an interference-channel table can be computed exactly. -/

noncomputable section
namespace Networks.ICSum

open Letters Letters.Channel Letters.Operational MeasureTheory Capacity

variable {α ι : Type} [Primcodable α]

theorem Raw.word_comp {c : α → Raw} {m t : α → ℕ} (hc : Computable c)
    (hm : Computable m) (ht : Computable t) : Computable fun a => (c a).word (m a) (t a) :=
  Primrec.list_getI.to_comp.comp
    (Primrec.list_getI.to_comp.comp (Computable.fst.comp (Computable.snd.comp hc)) hm) ht

theorem Raw.read_comp : Computable₂ Raw.read := by
  apply Primrec₂.to_comp
  apply Primrec₂.mk
  have hf : Primrec (fun a : Raw × List Bool =>
      a.1.2.2.2.foldr (fun p acc => if p.1 = a.2 then p.2 else acc) 0) := by
    refine Primrec.list_foldr
      (h := fun (a : Raw × List Bool) (p : (List Bool × ℕ) × ℕ) => if p.1.1 = a.2 then p.1.2 else p.2)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const 0) ?_
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_mod.comp hf (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))

def Raw.energyTest (c : Raw) (n : ℕ) : Bool :=
  let v := qSum (c.1+1) fun m => qSum (n+1) fun t => QCode.mul (c.word m t) (c.word m t)
  decide (v.val < QCode.val ((n+1) * (c.1+1),0,0))

theorem Raw.energyTest_comp : Computable₂ Raw.energyTest := by
  have hw : Computable (fun p : ((Raw × ℕ) × ℕ) × ℕ => p.1.1.1.word p.1.2 p.2) :=
    Raw.word_comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.fst) Computable.snd
  have hn : Computable (fun p : Raw × ℕ => p.2+1) := Computable.succ.comp Computable.snd
  have hm : Computable (fun p : Raw × ℕ => p.1.1+1) :=
    Computable.succ.comp (Computable.fst.comp Computable.fst)
  exact Computable₂.mk (QCode.lt_comp.comp
    (qSum_comp hm (qSum_comp (hn.comp Computable.fst) (QCode.mul_comp.comp hw hw).to₂).to₂)
    ((Primrec.nat_mul.to_comp.comp hn hm).pair (Computable.const (0,0))))

theorem Raw.energyTest_iff (c : Raw) (n : ℕ) :
    c.energyTest n = true ↔
      (∫ m, ‖(c.user n).X m‖ ^ 2 ∂Fano.uniform (c.user n).M) < (n+1 : ℕ) := by
  rw [energy_lt_iff, Raw.card]
  unfold Raw.energyTest
  dsimp only
  rw [decide_eq_true_eq, ← Rat.cast_lt (K := ℝ)]
  have hw (k : ℕ) : QCode.val (k,0,0) = k := by simp [QCode.val]
  simp only [qSum_val, QCode.val_mul, hw, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
    Nat.cast_mul, sq]
  rfl

variable [Fintype ι]

/-- A common block length, minus one, and one finite table per user. -/
abbrev Catalogue (ι : Type) [Fintype ι] := ℕ × (Fin (Fintype.card ι) → Raw)

namespace Catalogue

def row (c : Catalogue ι) (i : ι) : Raw := c.2 (Fintype.equivFin ι i)

def users (c : Catalogue ι) (i : ι) : User (c.1+1) := (row c i).user c.1

theorem row_comp (i : ι) : Computable (fun c : Catalogue ι => row c i) :=
  Primrec.fin_app.to_comp.comp Computable.snd (Computable.const _)

theorem sizes_comp (i : ι) : Computable (fun c : Catalogue ι => (row c i).1+1) :=
  Computable.succ.comp (Computable.fst.comp (row_comp i))

theorem card_comp : Computable (fun c : Catalogue ι => ∏ i, Fintype.card (users c i).M) := by
  suffices hh : Computable (fun c : Catalogue ι => ∏ i, ((row c i).1+1)) by
    refine hh.of_eq fun c => Finset.prod_congr rfl fun i _ => (Raw.card _ _).symm
  simp only [← Finset.prod_map_toList]
  induction (Finset.univ : Finset ι).toList with
  | nil => exact Computable.const _
  | cons i l ih => exact Primrec.nat_mul.to_comp.comp (sizes_comp i) ih

def energy (c : Catalogue ι) : Bool :=
  Finset.univ.toList.all fun i => (row c i).energyTest c.1

theorem energy_comp : Computable (energy (ι := ι)) := by
  unfold energy
  induction (Finset.univ : Finset ι).toList with
  | nil => exact Computable.const _
  | cons i l ih =>
    exact Primrec.and.to_comp.comp (Raw.energyTest_comp.comp (row_comp i) Computable.fst) ih

theorem energy_iff (c : Catalogue ι) :
    energy c = true ↔ ∀ i, (∫ m, ‖(users c i).X m‖ ^ 2 ∂Fano.uniform (users c i).M) <
      (c.1 + 1 : ℕ) := by
  simp only [energy, List.all_eq_true, Finset.mem_toList, Finset.mem_univ, forall_const,
    Raw.energyTest_iff, users]
  rfl

abbrev Labels (ι : Type) [Fintype ι] := Fin (Fintype.card ι) → ℕ

/-- Rational code for the noiseless signal at one receiver and one time. -/
def shift (H : ScalarIC ι) (c : Catalogue ι) (m : Labels ι) (i : ι) (t : ℕ) : QCode :=
  qSumF fun j => QCode.mul (QCode.surjective_val (H.gain i j)).choose
    ((row c j).word (m (Fintype.equivFin ι j)) t)

theorem shift_comp (H : ScalarIC ι) {c : α → Catalogue ι} {m : α → Labels ι}
    (i : ι) {t : α → ℕ} (hc : Computable c) (hm : Computable m) (ht : Computable t) :
    Computable fun a => shift H (c a) (m a) i (t a) :=
  qSumF_comp fun j => QCode.mul_comp.comp (Computable.const _)
    (Raw.word_comp ((row_comp j).comp hc) ((qRead_comp _).comp hm) ht)

def packed (c : Catalogue ι) (m : ScalarIC.Messages (users c)) : Labels ι :=
  fun i => (m ((Fintype.equivFin ι).symm i) :
    Fin ((row c ((Fintype.equivFin ι).symm i)).1 + 1)).val

theorem packed_apply (c : Catalogue ι) (m : ScalarIC.Messages (users c)) (i : ι) :
    packed c m (Fintype.equivFin ι i) = (m i : Fin ((row c i).1+1)).val := by
  exact congrArg (fun j => (m j : Fin ((row c j).1+1)).val)
    ((Fintype.equivFin ι).symm_apply_apply i)

theorem shift_eq (H : ScalarIC ι) (c : Catalogue ι) (m : ScalarIC.Messages (users c))
    (i : ι) (t : Fin (c.1+1)) :
    ((shift H c (packed c m) i t.val).val : ℝ) =
      H.signal (fun j => (users c j).X (m j)) i t := by
  have hv (r : ℚ) : (QCode.surjective_val r).choose.val = r := (QCode.surjective_val r).choose_spec
  simp only [shift, qSumF_val, QCode.val_mul, hv, packed_apply,
    Rat.cast_sum, Rat.cast_mul, ScalarIC.signal, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rfl

end Catalogue
end Networks.ICSum
