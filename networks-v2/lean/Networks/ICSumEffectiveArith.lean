import Capacity.Halting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-! Computable finite arithmetic on signed rational codes. The lengths and
alphabet sizes may vary with the input. -/

noncomputable section

namespace Networks.ICSum

open Capacity

variable {α ι : Type} [Primcodable α]

def qSum (n : ℕ) (f : ℕ → QCode) : QCode :=
  Nat.rec (motive := fun _ => QCode) (0,0,0) (fun i r => QCode.add r (f i)) n

def qProd (n : ℕ) (f : ℕ → QCode) : QCode :=
  Nat.rec (motive := fun _ => QCode) (1,0,0) (fun i r => QCode.mul r (f i)) n

theorem qSum_val (n : ℕ) (f : ℕ → QCode) :
    (qSum n f).val = ∑ i : Fin n, (f i.val).val := by
  induction n with
  | zero => simp [qSum, QCode.val]
  | succ n ih =>
    change (QCode.add (qSum n f) (f n)).val = _
    rw [QCode.val_add, ih, Fin.sum_univ_castSucc]
    rfl

theorem qProd_val (n : ℕ) (f : ℕ → QCode) :
    (qProd n f).val = ∏ i : Fin n, (f i.val).val := by
  induction n with
  | zero => simp [qProd, QCode.val]
  | succ n ih =>
    change (QCode.mul (qProd n f) (f n)).val = _
    rw [QCode.val_mul, ih, Fin.prod_univ_castSucc]
    rfl

theorem qSum_comp {n : α → ℕ} {f : α → ℕ → QCode}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable fun a => qSum (n a) (f a) :=
  Computable.nat_rec (h := fun a p => QCode.add p.2 (f a p.1)) hn
    (Computable.const (0,0,0))
    (QCode.add_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂

theorem qProd_comp {n : α → ℕ} {f : α → ℕ → QCode}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable fun a => qProd (n a) (f a) :=
  Computable.nat_rec (h := fun a p => QCode.mul p.2 (f a p.1)) hn
    (Computable.const (1,0,0))
    (QCode.mul_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂

def qSumF [Fintype ι] (f : ι → QCode) : QCode :=
  Finset.univ.toList.foldr (fun i r => QCode.add (f i) r) (0,0,0)

def qProdF [Fintype ι] (f : ι → QCode) : QCode :=
  Finset.univ.toList.foldr (fun i r => QCode.mul (f i) r) (1,0,0)

theorem qSumF_val [Fintype ι] (f : ι → QCode) :
    (qSumF f).val = ∑ i, (f i).val := by
  rw [← Finset.sum_map_toList]
  unfold qSumF
  induction (Finset.univ : Finset ι).toList with
  | nil => simp [QCode.val]
  | cons i l ih => simp only [List.foldr_cons, QCode.val_add, ih, List.map_cons, List.sum_cons]

theorem qProdF_val [Fintype ι] (f : ι → QCode) :
    (qProdF f).val = ∏ i, (f i).val := by
  rw [← Finset.prod_map_toList]
  unfold qProdF
  induction (Finset.univ : Finset ι).toList with
  | nil => simp [QCode.val]
  | cons i l ih => simp only [List.foldr_cons, QCode.val_mul, ih, List.map_cons, List.prod_cons]

theorem qSumF_comp [Fintype ι] {f : α → ι → QCode}
    (hf : ∀ i, Computable (fun a => f a i)) :
    Computable fun a => qSumF (f a) := by
  unfold qSumF
  induction (Finset.univ : Finset ι).toList with
  | nil => exact Computable.const _
  | cons i l ih => exact QCode.add_comp.comp (hf i) ih

theorem qProdF_comp [Fintype ι] {f : α → ι → QCode}
    (hf : ∀ i, Computable (fun a => f a i)) :
    Computable fun a => qProdF (f a) := by
  unfold qProdF
  induction (Finset.univ : Finset ι).toList with
  | nil => exact Computable.const _
  | cons i l ih => exact QCode.mul_comp.comp (hf i) ih

theorem qRead_comp {k : ℕ} (i : Fin k) : Computable (fun m : Fin k → ℕ => m i) :=
  Primrec.fin_app.to_comp.comp Computable.id (Computable.const i)

/-- All binary answer patterns, ordered first by their heads. -/
def bitLists (n : ℕ) : List (List Bool) :=
  Nat.rec (motive := fun _ => List (List Bool)) [[]]
    (fun _ l => l.map (true :: ·) ++ l.map (false :: ·)) n

def qSumBits (n : ℕ) (f : List Bool → QCode) : QCode :=
  qSum (bitLists n).length fun i => f ((bitLists n).getI i)

/-- Sum over all jointly transmitted labels, handling the empty family as one tuple. -/
def qSumPiFin : {k : ℕ} → (Fin k → ℕ) → ((Fin k → ℕ) → QCode) → QCode
  | 0, _, f => f (fun _ => 0)
  | k + 1, M, f => qSum (M 0) fun j =>
      qSumPiFin (k := k) (fun i => M i.succ) (fun m => f (Fin.cons j m))

def qSumPi [Fintype ι] (M : ι → ℕ) (f : (Fin (Fintype.card ι) → ℕ) → QCode) : QCode :=
  qSumPiFin (fun i => M ((Fintype.equivFin ι).symm i)) f

end Networks.ICSum
