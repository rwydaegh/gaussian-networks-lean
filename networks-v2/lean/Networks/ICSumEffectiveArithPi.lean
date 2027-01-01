import Networks.ICSumEffectiveArith
import Mathlib.Data.List.GetD

/-! Evaluation of sums over Boolean response patterns and joint messages. -/

noncomputable section

namespace Networks.ICSum

open Capacity

variable {α ι : Type} [Primcodable α]

theorem bitLists_comp : Computable bitLists := by
  have hm (b : Bool) : Primrec fun l : List (List Bool) => l.map (b :: ·) :=
    Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const b) Primrec.snd).to₂
  exact Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × List (List Bool)) =>
    p.2.map (true :: ·) ++ p.2.map (false :: ·)) Computable.id (Computable.const [[]])
    (Computable.list_append.comp ((hm true).to_comp.comp (Computable.snd.comp Computable.snd))
      ((hm false).to_comp.comp (Computable.snd.comp Computable.snd))).to₂

theorem qSumBits_comp {n : α → ℕ} {f : α → List Bool → QCode}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable fun a => qSumBits (n a) (f a) :=
  qSum_comp (Computable.list_length.comp (bitLists_comp.comp hn))
    (hf.comp Computable.fst (Primrec.list_getI.to_comp.comp
      (bitLists_comp.comp (hn.comp Computable.fst)) Computable.snd)).to₂

theorem bitLists_sum (n : ℕ) (f : List Bool → ℚ) :
    ((bitLists n).map f).sum = ∑ m : Fin n → Bool, f (List.ofFn m) := by
  induction n generalizing f with
  | zero =>
    rw [Fintype.sum_unique]
    simp [bitLists]
  | succ n ih =>
    change ((((bitLists n).map (true :: ·)) ++
      ((bitLists n).map (false :: ·))).map f).sum = _
    rw [List.map_append, List.sum_append, List.map_map, List.map_map, ih, ih,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
        (fun m => f (List.ofFn m)), Fintype.sum_prod_type, Fintype.sum_bool]
    simp [Fin.consEquiv_apply, List.ofFn_succ]

theorem qSumBits_val (n : ℕ) (f : List Bool → QCode) :
    (qSumBits n f).val = ∑ m : Fin n → Bool, (f (List.ofFn m)).val := by
  unfold qSumBits
  rw [qSum_val, ← bitLists_sum n (fun b => (f b).val),
    ← Fin.sum_univ_fun_getElem]
  apply Finset.sum_congr rfl
  intro i _
  rw [List.getI_eq_getElem _ i.isLt]

theorem qSumPiFin_val {k : ℕ} (M : Fin k → ℕ) (f : (Fin k → ℕ) → QCode) :
    (qSumPiFin M f).val = ∑ m : (i : Fin k) → Fin (M i), (f (fun i => (m i).val)).val := by
  induction k with
  | zero =>
    rw [qSumPiFin, Fintype.sum_unique]
    congr 2
    exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [qSumPiFin, qSum_val,
      ← (Fin.consEquiv (fun i : Fin (k+1) => Fin (M i))).sum_comp
        (fun m => (f (fun i => (m i).val)).val), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    apply Finset.sum_congr rfl
    intro t _
    congr 2
    funext i
    cases i using Fin.cases <;> simp [Fin.consEquiv_apply]

theorem qSumPi_val [Fintype ι] [DecidableEq ι] (M : ι → ℕ)
    (f : (Fin (Fintype.card ι) → ℕ) → QCode) :
    (qSumPi M f).val = ∑ m : (i : ι) → Fin (M i),
      (f (fun i => (m ((Fintype.equivFin ι).symm i)).val)).val := by
  rw [qSumPi, qSumPiFin_val]
  exact ((Equiv.piCongrLeft' (fun i => Fin (M i)) (Fintype.equivFin ι)).sum_comp
    (fun m => (f (fun i => (m i).val)).val)).symm

private theorem cons_comp {k : ℕ} :
    Computable₂ (fun (j : ℕ) (m : Fin k → ℕ) => (Fin.cons j m : Fin (k+1) → ℕ)) := by
  apply Primrec₂.to_comp
  apply Primrec.fin_curry.mpr
  apply Primrec₂.mk
  have h (i : Fin (k+1)) :
      Primrec (fun p : ℕ × (Fin k → ℕ) => (Fin.cons p.1 p.2 : Fin (k+1) → ℕ) i) := by
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact Primrec.fst
    | succ i =>
      simp only [Fin.cons_succ]
      exact Primrec.fin_app.comp Primrec.snd (Primrec.const i)
  exact (Primrec.fin_curry₁.mpr h).comp Primrec.snd Primrec.fst

theorem qSumPiFin_comp {k : ℕ} {M : α → Fin k → ℕ}
    {f : α → (Fin k → ℕ) → QCode}
    (hM : ∀ i, Computable (fun a => M a i)) (hf : Computable₂ f) :
    Computable fun a => qSumPiFin (M a) (f a) := by
  induction k generalizing α with
  | zero =>
    simp only [qSumPiFin]
    exact hf.comp Computable.id (Computable.const _)
  | succ k ih =>
    simp only [qSumPiFin]
    refine qSum_comp (hM 0) ?_
    apply Computable₂.mk
    exact ih (M := fun a : α × ℕ => fun i => M a.1 i.succ)
      (f := fun a m => f a.1 (Fin.cons a.2 m))
      (fun i => (hM i.succ).comp Computable.fst)
      (hf.comp (Computable.fst.comp Computable.fst)
        (cons_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)).to₂

theorem qSumPi_comp [Fintype ι] {M : α → ι → ℕ}
    {f : α → (Fin (Fintype.card ι) → ℕ) → QCode}
    (hM : ∀ i, Computable (fun a => M a i)) (hf : Computable₂ f) :
    Computable fun a => qSumPi (M a) (f a) :=
  qSumPiFin_comp (M := fun a i => M a ((Fintype.equivFin ι).symm i))
    (fun i => hM ((Fintype.equivFin ι).symm i)) hf

end Networks.ICSum
