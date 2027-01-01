import Networks.ICSumEffectiveArith
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
A computable sum over dependent products of finite alphabets. The number of
senders and the alphabet sizes may all vary with the search input.
-/

noncomputable section

namespace Networks.ICSum

open Capacity

private def extendRows (r : ℕ) (l : List (List ℕ)) : List (List ℕ) :=
  (List.range r).flatMap fun j => l.map fun row => row ++ [j]

private theorem extendRows_comp : Computable₂ extendRows := by
  apply Primrec₂.to_comp
  apply Primrec₂.mk
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
    (Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_concat.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂

private theorem extendRows_sum (r : ℕ) (l : List (List ℕ)) (f : List ℕ → ℚ) :
    ((extendRows r l).map f).sum =
      ∑ j : Fin r, (l.map fun row => f (row ++ [j.val])).sum := by
  induction r with
  | zero => simp [extendRows]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    unfold extendRows at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
    simp [List.map_map, Function.comp_def]

/-- Start with the one empty row and successively append the new symbol. -/
private def rows (n : ℕ) (M : ℕ → ℕ) : List (List ℕ) :=
  Nat.rec (motive := fun _ => List (List ℕ)) [[]] (fun i l => extendRows (M i) l) n

private theorem rows_sum (n : ℕ) (M : ℕ → ℕ) (f : List ℕ → ℚ) :
    ((rows n M).map f).sum =
      ∑ m : (i : Fin n) → Fin (M i.val), f (List.ofFn fun i : Fin n => (m i).val) := by
  induction n generalizing f with
  | zero =>
    rw [Fintype.sum_unique]
    simp [rows]
  | succ n ih =>
    change ((extendRows (M n) (rows n M)).map f).sum = _
    rw [extendRows_sum,
      ← (Fin.snocEquiv (fun i : Fin (n+1) => Fin (M i.val))).sum_comp
        (fun m => f (List.ofFn fun i : Fin (n+1) => (m i).val)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Fin.snocEquiv_apply, List.ofFn_succ', Fin.snoc_last, Fin.snoc_castSucc,
      List.concat_eq_append]

/-- Sum a signed rational function on a variable number of message indices. -/
def vSum (n : ℕ) (M : ℕ → ℕ) (f : List ℕ → QCode) : QCode :=
  qSum (rows n M).length fun i => f ((rows n M).getI i)

theorem vSum_val (n : ℕ) (M : ℕ → ℕ) (f : List ℕ → QCode) :
    (vSum n M f).val =
      ∑ m : (i : Fin n) → Fin (M i.val), (f (List.ofFn fun i : Fin n => (m i).val)).val := by
  rw [vSum, qSum_val, ← rows_sum n M (fun m => (f m).val), ← Fin.sum_univ_fun_getElem]
  apply Finset.sum_congr rfl
  intro i _
  rw [List.getI_eq_getElem _ i.isLt]

theorem vSum_comp {α : Type} [Primcodable α] {n : α → ℕ} {M : α → ℕ → ℕ}
    {f : α → List ℕ → QCode} (hn : Computable n) (hM : Computable₂ M)
    (hf : Computable₂ f) : Computable fun a => vSum (n a) (M a) (f a) := by
  have hr : Computable fun a => rows (n a) (M a) :=
    Computable.nat_rec (h := fun a p => extendRows (M a p.1) p.2) hn (Computable.const [[]])
      (extendRows_comp.comp (hM.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)).to₂
  exact qSum_comp (Computable.list_length.comp hr)
    (hf.comp Computable.fst
      (Primrec.list_getI.to_comp.comp (hr.comp Computable.fst) Computable.snd)).to₂

end Networks.ICSum
