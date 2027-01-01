import Networks.GapGraphLink
import Mathlib.Computability.Halting

/-! Number the cliques of the packing graph by question and local clique label. -/

namespace Networks.GapGraphLink

open GapCore

/-- Label zero is the anchor clique. Positive labels enumerate its copies. -/
def optionIndex (slots : ℕ) : Option (Fin slots) ≃ Fin (slots + 1) where
  toFun i := i.elim 0 Fin.succ
  invFun i := Fin.cases none some i
  left_inv i := by cases i <;> simp
  right_inv i := by refine Fin.cases ?_ (fun _ => ?_) i <;> simp

/-- The order on cliques is question, then local clique label. -/
def cliqueIndex (n slots : ℕ) : Fin n × Option (Fin slots) ≃ Fin (n * (slots + 1)) :=
  (Equiv.prodCongr (Equiv.refl _) (optionIndex slots)).trans finProdFinEquiv

theorem cliqueIndex_symm_question {n slots : ℕ} (i : Fin (n * (slots + 1))) :
    (((cliqueIndex n slots).symm i).1 : ℕ) = i.val / (slots + 1) := by
  rfl

theorem cliqueIndex_symm_label {n slots : ℕ} (i : Fin (n * (slots + 1))) :
    (optionIndex slots ((cliqueIndex n slots).symm i).2).val = i.val % (slots + 1) := by
  change (optionIndex slots ((optionIndex slots).symm (finProdFinEquiv.symm i).2)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

abbrev count (slots : ℕ) (n : ℕ → ℕ) (e : ℕ) : ℕ := n e * (slots + 1)

theorem count_computable (slots : ℕ) {n : ℕ → ℕ} (hn : Computable n) :
    Computable (count slots n) :=
  Primrec.nat_mul.to_comp.comp hn (Computable.const (slots + 1))

theorem count_pos (slots : ℕ) {n : ℕ → ℕ} (hn : ∀ e, 0 < n e) (e : ℕ) :
    0 < count slots n e :=
  Nat.mul_pos (hn e) (Nat.succ_pos _)

variable {n : ℕ → ℕ} {slots : ℕ}
  {E : ∀ e, EdgeSet (Fin (n e) × Option (Fin slots)) (Fin slots)}

def edges (E : ∀ e, EdgeSet (Fin (n e) × Option (Fin slots)) (Fin slots)) (e : ℕ) :
    EdgeSet (Fin (count slots n e)) (Fin slots) :=
  relabelEdges (cliqueIndex (n e) slots) (E e)

theorem perfect {e : ℕ} (h : Perfect (E e)) : Perfect (edges E e) :=
  perfect_relabel _ h

theorem sound {δ : ℝ} {e : ℕ} (h : Sound (E e) δ) : Sound (edges E e) δ :=
  sound_relabel _ h

theorem cliques {e : ℕ} (h : ∀ j, cliqueEdges j ⊆ E e) (j : Fin (count slots n e)) :
    cliqueEdges j ⊆ edges E e :=
  clique_subset_relabel _ h j

theorem bounded {Δ : ℕ} {e : ℕ} (h : Heat.Bounded Δ (E e)) :
    Heat.Bounded Δ (edges E e) :=
  bounded_relabel _ h

end Networks.GapGraphLink
