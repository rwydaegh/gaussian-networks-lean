import Capacity.LayoutSpec
import Capacity.LayoutSearch
import Mathlib.Order.Interval.Finset.Fin

/-! Compute the height of each question fibre and the rank of each occurrence
in the order used by the port assignment. -/

namespace Capacity
open Nat.Partrec (Code)

variable {A d : ℕ} {κ value : ℝ} {F : FiniteGames A value}

namespace TableAccess

private def occurrenceQuestion (u : TableAccess F) (c : Code) (i : ℕ) : ℕ :=
  u.question (c, i / 2, decide (i % 2 = 1))

private theorem occurrenceQuestion_comp (u : TableAccess F) :
    Computable₂ u.occurrenceQuestion := by
  let divTwo := Primrec.nat_div.to_comp.comp (Computable.snd : Computable (Prod.snd : Code × ℕ → ℕ))
    (Computable.const 2)
  let modTwo := Primrec.nat_mod.to_comp.comp (Computable.snd : Computable (Prod.snd : Code × ℕ → ℕ))
    (Computable.const 2)
  exact Computable₂.mk (u.question_comp.comp (Computable.fst.pair
    (divTwo.pair (Primrec.eq.decide.to_comp.comp modTwo (Computable.const 1)))))

private theorem occurrenceQuestion_eq (u : TableAccess F) (c : Code)
    (i : Fin ((F.game c).tests * 2)) :
    u.occurrenceQuestion c i.val = ((F.game c).question ((F.game c).occurrenceIndex.symm i)).val := by
  change _ = ((F.game c).question (i.divNat, finTwoEquiv i.modNat)).val
  have hb : finTwoEquiv i.modNat = decide (i.val % 2 = 1) := by
    rw [Bool.eq_iff_iff]
    simp [finTwoEquiv, Fin.ext_iff, Fin.modNat]
  simpa only [occurrenceQuestion, hb, Fin.divNat] using
    u.question_eq c i.divNat (decide (i.val % 2 = 1))

private def inQuestion (u : TableAccess F) (p : Code × ℕ) (i : ℕ) : Bool :=
  decide (u.occurrenceQuestion p.1 i = p.2)

private theorem inQuestion_comp (u : TableAccess F) : Computable₂ u.inQuestion :=
  Computable₂.mk (Primrec.eq.decide.to_comp.comp
    (u.occurrenceQuestion_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
    (Computable.snd.comp Computable.fst))

private theorem inQuestion_eq (u : TableAccess F) (c : Code) (x : Fin (F.game c).questions)
    (i : Fin ((F.game c).tests * 2)) :
    u.inQuestion (c, x.val) i.val = true ↔ i ∈ (F.game c).occurrences x := by
  simp [inQuestion, u.occurrenceQuestion_eq, FiniteGame.occurrences, Fin.ext_iff]

private theorem prefix_eq (u : TableAccess F) (c : Code) (x : Fin (F.game c).questions)
    (n : ℕ) (hn : n ≤ (F.game c).tests * 2) :
    LayoutSearch.count u.inQuestion (c, x.val) n =
      (((F.game c).occurrences x).filter fun i => i.val < n).card := by
  rw [LayoutSearch.count_eq]
  refine Finset.card_bij' (fun i hi => ⟨i, (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le hn⟩)
    (fun i _ => i.val) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro i hi
    have h := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(u.inQuestion_eq c x ⟨i, (Finset.mem_range.mp h.1).trans_le hn⟩).mp
      h.2, Finset.mem_range.mp h.1⟩
  · intro i hi
    have h := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2, (u.inQuestion_eq c x i).mpr h.1⟩

private def height (u : TableAccess F) (p : Code × ℕ) : ℕ :=
  LayoutSearch.count u.inQuestion p ((F.game p.1).tests * 2)

private theorem height_comp (u : TableAccess F) : Computable u.height :=
  (LayoutSearch.count_comp u.inQuestion_comp).comp Computable.id
    (Primrec.nat_mul.to_comp.comp (u.tests_comp.comp Computable.fst) (Computable.const 2))

private theorem height_eq (u : TableAccess F) (c : Code) (x : Fin (F.game c).questions) :
    u.height (c, x.val) = (F.game c).height x := by
  rw [height, u.prefix_eq c x _ le_rfl]
  simp

private theorem rank_eq {m : ℕ} (S : Finset (Fin m)) (i : S) :
    (S.filter fun j => j.val < i.val.val).card = ((S.orderIsoOfFin rfl).symm i).val := by
  let e := S.orderIsoOfFin rfl
  rw [← Fin.card_Iio (e.symm i)]
  refine Finset.card_bij' (fun j hj => e.symm ⟨j, (Finset.mem_filter.mp hj).1⟩)
    (fun j _ => (e j).val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Iio.mpr (e.symm.lt_iff_lt.mpr (Finset.mem_filter.mp hj).2)
  · intro j hj
    refine Finset.mem_filter.mpr ⟨(e j).prop, ?_⟩
    have h : e j < e (e.symm i) := e.lt_iff_lt.mpr (Finset.mem_Iio.mp hj)
    change (e j).val.val < (e (e.symm i)).val.val at h
    rwa [e.apply_symm_apply] at h
  · intro j hj
    exact congrArg Subtype.val (e.apply_symm_apply ⟨j, (Finset.mem_filter.mp hj).1⟩)
  · intro j hj
    exact e.symm_apply_apply j

private def portCode (u : TableAccess F) (p : Code × ℕ × Bool) : ℕ × ℕ :=
  let x := u.question p
  let i := (bif p.2.2 then 1 else 0) + 2 * p.2.1
  (x, LayoutSearch.count u.inQuestion (p.1, x) i)

private theorem portCode_comp (u : TableAccess F) : Computable u.portCode := by
  have ht : Computable (fun p : Code × ℕ × Bool => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hb : Computable (fun p : Code × ℕ × Bool => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hi := Primrec.nat_add.to_comp.comp (hb.cond (Computable.const 1) (Computable.const 0))
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) ht)
  exact u.question_comp.pair ((LayoutSearch.count_comp u.inQuestion_comp).comp
    (Computable.fst.pair u.question_comp) hi)

private theorem portCode_eq (u : TableAccess F) {B : ∀ n : ℕ, 0 < n → Expansion d κ n}
    (c : Code) (t : (F.ports B c).T) (b : Bool) :
    u.portCode (c, t.val, b) =
      (((F.ports B c).game.port (t,b)).1.val, ((F.ports B c).game.port (t,b)).2.val) := by
  let G := F.game c
  let x := G.question (t, b)
  let i := G.occurrenceIndex (t, b)
  have hi : i ∈ G.occurrences x := by simp [i, x, FiniteGame.occurrences]
  have hidx : (bif b then 1 else 0) + 2 * t.val = i.val := by cases b <;> rfl
  change u.portCode (c, t.val, b) = (x.val, ((G.occurrences x).orderIsoOfFin rfl).symm ⟨i, hi⟩ |>.val)
  have hq : u.question (c, t.val, b) = x.val := u.question_eq c t b
  simp only [portCode, hq, hidx]
  rw [u.prefix_eq c x i.val i.isLt.le, rank_eq _ ⟨i, hi⟩]

/-- Computable tables for the input game and the expanding actions give
computable access to the padded game. -/
theorem ports {B : ∀ n : ℕ, 0 < n → Expansion d κ n}
    (u : TableAccess F) (v : ExpansionAccess B) : Nonempty (PortAccess (F.ports B)) := by
  let h (p : Code × ℕ × ℕ × ℕ) := u.height (p.1, p.2.2.1)
  have hc : Computable h := u.height_comp.comp
    (Computable.fst.pair (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  refine ⟨{
    questions_comp := u.questions_comp
    tests_comp := u.tests_comp
    copies := v.copies ∘ u.height
    port := u.portCode
    step := fun p => v.step (h p, p.2.1, p.2.2.2)
    losing := u.losing
    copies_comp := v.copies_comp.comp u.height_comp
    port_comp := u.portCode_comp
    step_comp := v.step_comp.comp (hc.pair ((Computable.fst.comp Computable.snd).pair
      (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    losing_comp := u.losing_comp
    copies_eq := ?_
    port_eq := u.portCode_eq
    step_eq := ?_
    losing_eq := u.losing_eq
  }⟩
  · intro c x
    change v.copies (u.height (c, x.val)) =
      (B _ ((F.game c).height_pos x)).copies
    rw [u.height_eq c x, v.copies_eq _ ((F.game c).height_pos x)]
  · intro c g x z
    change v.step (u.height (c, x.val), g.val, z.val) =
      ((B _ ((F.game c).height_pos x)).step g z).val
    rw [u.height_eq c x]
    exact v.step_eq _ ((F.game c).height_pos x) g z

end TableAccess
end Capacity
