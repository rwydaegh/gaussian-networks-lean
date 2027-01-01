import Networks.ICSumVariableCode
import Networks.ICSumVariableSum
import Networks.ICSumEffectiveSuccess

/-! Uniform effective tests for the sum capacity of a scalar interference
channel. The same test procedure takes the user count and all rational
gains as input. There is no promise on the signs or sizes of the gains. -/

noncomputable section
namespace Networks.ICSum

open Letters Letters.Operational MeasureTheory Capacity Filter
open scoped Topology

namespace Variable

variable {α : Type} [Primcodable α]

/-- At each time sum the rational contributions of all transmitting users. -/
def shift (p : Input) (c : Book) (m : List ℕ) (i t : ℕ) : QCode :=
  qSum p.1 fun j => QCode.mul ((p.2.getI i).getI j)
    ((row c j).word (m.getI j) t)

theorem shift_comp {p : α → Input} {c : α → Book} {m : α → List ℕ} {i t : α → ℕ}
    (hp : Computable p) (hc : Computable c) (hm : Computable m) (hi : Computable i)
    (ht : Computable t) : Computable fun a => shift (p a) (c a) (m a) (i a) (t a) := by
  refine qSum_comp (Computable.fst.comp hp) ?_
  apply Computable₂.mk
  exact QCode.mul_comp.comp
    (Primrec.list_getI.to_comp.comp ((Primrec.list_getI.to_comp.comp
      (Computable.snd.comp hp) hi).comp Computable.fst) Computable.snd)
    (Raw.word_comp (row_comp.comp (hc.comp Computable.fst) Computable.snd)
      (Primrec.list_getI.to_comp.comp (hm.comp Computable.fst) Computable.snd)
      (ht.comp Computable.fst))

def pack (p : Input) (c : Book) (m : ScalarIC.Messages (users p c)) : List ℕ :=
  List.ofFn fun i : Fin p.1 => (m i : Fin ((row c i.val).1+1)).val

theorem pack_get (p : Input) (c : Book) (m : ScalarIC.Messages (users p c)) (i : Fin p.1) :
    (pack p c m).getI i.val = (m i : Fin ((row c i.val).1+1)).val := by
  unfold pack
  rw [List.getI_eq_getElem _ (by simp), List.getElem_ofFn]

theorem shift_eq (p : Input) (c : Book) (m : ScalarIC.Messages (users p c))
    (i : Fin p.1) (t : Fin (c.1+1)) :
    ((shift p c (pack p c m) i.val t.val).val : ℝ) =
      (channel p).signal (fun j => (users p c j).X (m j)) i t := by
  simp only [shift, qSum_val, QCode.val_mul, pack_get, Rat.cast_sum, Rat.cast_mul,
    ScalarIC.signal, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  rfl

/-- Average the conditional success certificates over independent messages. -/
def good (p : Input) (c : Book) (i t k : ℕ) : QCode :=
  QCode.div
    (vSum p.1 (fun j => (row c j).1 + 1) fun m =>
      (row c i).successLower c.1 (m.getI i) (shift p c m i) t k)
    (∏ j, Fintype.card (users p c j).M, 0, 0)

def bound (p : Input) (c : Book) (t k : ℕ) : QCode :=
  qSum p.1 fun i => QCode.add (1,0,0) (QCode.neg (good p c i t k))

theorem good_comp {p : α → Input} {c : α → Book} {i t k : α → ℕ}
    (hp : Computable p) (hc : Computable c) (hi : Computable i)
    (ht : Computable t) (hk : Computable k) :
    Computable fun a => good (p a) (c a) (i a) (t a) (k a) := by
  refine QCode.div_comp.comp
    (vSum_comp (Computable.fst.comp hp)
      (sizes_comp.comp (hc.comp Computable.fst) Computable.snd).to₂ ?_)
    ((card_comp.comp (hp.pair hc)).pair (Computable.const _))
  apply Computable₂.mk
  exact Raw.successLower_comp ((row_comp.comp hc hi).comp Computable.fst)
    (Computable.fst.comp (hc.comp Computable.fst))
    (Primrec.list_getI.to_comp.comp Computable.snd (hi.comp Computable.fst))
    (shift_comp (hp.comp (Computable.fst.comp Computable.fst))
      (hc.comp (Computable.fst.comp Computable.fst)) (Computable.snd.comp Computable.fst)
      (hi.comp (Computable.fst.comp Computable.fst)) Computable.snd).to₂
    (ht.comp Computable.fst) (hk.comp Computable.fst)

theorem bound_comp :
    Computable (fun z : Input × Book × ℕ × ℕ => bound z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  refine qSum_comp (Computable.fst.comp Computable.fst) ?_
  apply Computable₂.mk
  exact QCode.add_comp.comp (Computable.const _) (QCode.neg_comp.comp
    (good_comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))))

theorem good_spec (p : Input) (c : Book) (i : Fin p.1) :
    Below (fun t k => ((good p c i.val t k).val : ℝ)) (success (channel p) (users p c) i) := by
  have hv (r : ℕ) : QCode.val (r,0,0) = r := by simp [QCode.val]
  rw [success_eq]
  simp only [good, QCode.val_div, vSum_val, hv, Rat.cast_div, Rat.cast_sum,
    Rat.cast_natCast, Nat.cast_prod, Rat.cast_prod]
  refine Below.div ?_ (by positivity)
  apply Below.sum
  intro m
  change ScalarIC.Messages (users p c) at m
  change Below (fun t k => (((row c i.val).successLower c.1
    ((pack p c m).getI i.val) (shift p c (pack p c m) i.val) t k).val : ℝ)) _
  simp only [pack_get]
  exact Raw.successLower_spec _ _ _ _ _ (shift_eq p c m i)

theorem bound_spec (p : Input) (c : Book) :
    (∀ t k, (channel p).jointError (users p c) ≤ ((bound p c t k).val : ℝ)) ∧
      ∃ g : ℕ → ℝ, (∀ t, Tendsto (fun k => ((bound p c t k).val : ℝ)) atTop (𝓝 (g t))) ∧
        Tendsto g atTop (𝓝 (∑ i, (1 - success (channel p) (users p c) i))) := by
  have ho : QCode.val (1,0,0) = 1 := by norm_num [QCode.val]
  simp only [bound, qSum_val, QCode.val_add, ho, QCode.val_neg, Rat.cast_sum,
    Rat.cast_sub, Rat.cast_one, ← sub_eq_add_neg]
  obtain ⟨hl,ht⟩ := Below.failure (good_spec p c)
  exact ⟨fun t k => (failure_bounds (channel p) _).1.trans (hl t k), ht⟩

end Variable
end Networks.ICSum
