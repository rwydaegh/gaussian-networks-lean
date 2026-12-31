import Capacity.LayoutSpec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD

/-! A finite game description consists of the two sizes, the question indices
in test order, and the losing flags in lexicographic test and answer order. -/

namespace Capacity
open Nat.Partrec (Code)

namespace FiniteGame

variable {A : ℕ} (G : FiniteGame A)

private def lossIndex : (Fin G.tests × Fin A) × Fin A ≃ Fin (G.tests * A * A) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

/-- Store the question count, test count, question list and losing list.
Each test lists its question for `false` before its question for `true`.
The second answer varies fastest in the losing list. -/
def encode : ℕ × ℕ × List ℕ × List Bool :=
  (G.questions, G.tests,
    List.ofFn fun i => (G.question (G.occurrenceIndex.symm i)).val,
    List.ofFn fun i =>
      let p := G.lossIndex.symm i
      decide ((p.1.2, p.2) ∈ G.losing p.1.1))

private theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem encode_question (t : Fin G.tests) (b : Bool) :
    G.encode.2.2.1.getD ((bif b then 1 else 0) + 2 * t.val) 0 =
      (G.question (t, b)).val := by
  have hi : (G.occurrenceIndex (t, b)).val = (bif b then 1 else 0) + 2 * t.val := by
    cases b <;> rfl
  change (List.ofFn _).getD _ _ = _
  rw [← hi, getD_ofFn, Equiv.symm_apply_apply]

private theorem encode_losing (t : Fin G.tests) (a b : Fin A) :
    G.encode.2.2.2.getD (b.val + A * (a.val + A * t.val)) false =
      decide ((a,b) ∈ G.losing t) := by
  have hi : (G.lossIndex ((t, a), b)).val = b.val + A * (a.val + A * t.val) := rfl
  change (List.ofFn _).getD _ _ = _
  rw [← hi, getD_ofFn, Equiv.symm_apply_apply]

end FiniteGame

namespace FiniteGames

/-- Computability of the serialized game family gives computability of
both game sizes and of the two table lookups. -/
theorem tableAccess_of_encode {A : ℕ} {value : ℝ} (F : FiniteGames A value)
    (hc : Computable (fun c => (F.game c).encode)) : Nonempty (TableAccess F) := by
  have hq : Computable (fun c => (F.game c).encode.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hc))
  have hl : Computable (fun c => (F.game c).encode.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hc))
  refine ⟨{
    questions_comp := Computable.fst.comp hc
    tests_comp := Computable.fst.comp (Computable.snd.comp hc)
    question := fun p => (F.game p.1).encode.2.2.1.getD
      ((bif p.2.2 then 1 else 0) + 2 * p.2.1) 0
    losing := fun p => (F.game p.1).encode.2.2.2.getD
      (p.2.2.2 + A * (p.2.2.1 + A * p.2.1)) false
    question_comp := ?_
    losing_comp := ?_
    question_eq := fun c => (F.game c).encode_question
    losing_eq := fun c => (F.game c).encode_losing
  }⟩
  · have ht : Computable (fun p : Code × ℕ × Bool => p.2.1) :=
      Computable.fst.comp Computable.snd
    have hb : Computable (fun p : Code × ℕ × Bool => p.2.2) :=
      Computable.snd.comp Computable.snd
    have hi := Primrec.nat_add.to_comp.comp (hb.cond (Computable.const 1) (Computable.const 0))
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) ht)
    exact (Primrec.list_getD 0).to_comp.comp (hq.comp Computable.fst) hi
  · have ht : Computable (fun p : Code × ℕ × ℕ × ℕ => p.2.1) :=
      Computable.fst.comp Computable.snd
    have ha : Computable (fun p : Code × ℕ × ℕ × ℕ => p.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hb : Computable (fun p : Code × ℕ × ℕ × ℕ => p.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hta := Primrec.nat_add.to_comp.comp ha
      (Primrec.nat_mul.to_comp.comp (Computable.const A) ht)
    have hi := Primrec.nat_add.to_comp.comp hb
      (Primrec.nat_mul.to_comp.comp (Computable.const A) hta)
    exact (Primrec.list_getD false).to_comp.comp (hl.comp Computable.fst) hi

end FiniteGames
end Capacity
