import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! The finite projective planes and their special linear actions used in game.tex. -/

namespace Capacity.Projective

open scoped LinearAlgebra.Projectivization
noncomputable section

/-- The number of points of the projective plane over the field of order `p`. -/
def size (p : ℕ) : ℕ := p ^ 2 + p + 1

abbrev SL (p : ℕ) := Matrix.SpecialLinearGroup (Fin 3) (ZMod p)

variable (p : ℕ) [Fact p.Prime]

abbrev Point := ℙ (ZMod p) (Fin 3 → ZMod p)

theorem card_point : Nat.card (Point p) = size p := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdim : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hcard : Nat.card (ZMod p) = p := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Projectivization.card_of_finrank _ _ hdim, hcard]
  simp [size, Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]

/-- Index the projective points by a finite interval. -/
def pointEquiv : Point p ≃ Fin (size p) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : Fintype (Point p) := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans (card_point p))

/-- The projective action of the special linear group in the chosen indexing. -/
def perm : SL p →* Equiv.Perm (Fin (size p)) :=
  (pointEquiv p).permCongrHom.toMonoidHom.comp (MulAction.toPermHom (SL p) (Point p))

@[simp] theorem perm_pointEquiv (g : SL p) (x : Point p) :
    perm p g (pointEquiv p x) = pointEquiv p (g • x) := by
  change pointEquiv p (g • (pointEquiv p).symm (pointEquiv p x)) = _
  rw [Equiv.symm_apply_apply]

/-- The projective action is doubly transitive on the finite interval. -/
theorem exists_perm_apply_eq_pair {a b c d : Fin (size p)} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ g : SL p, perm p g a = c ∧ perm p g b = d := by
  let e := pointEquiv p
  obtain ⟨g, hg₁, hg₂⟩ :=
    (MulAction.is_two_pretransitive_iff (G := SL p) (α := Point p)).mp inferInstance
      (e.symm.injective.ne hab) (e.symm.injective.ne hcd)
  refine ⟨g, ?_, ?_⟩
  · simpa only [e, ← perm_pointEquiv, Equiv.apply_symm_apply] using congrArg e hg₁
  · simpa only [e, ← perm_pointEquiv, Equiv.apply_symm_apply] using congrArg e hg₂

/-- The projective action is transitive on the finite interval. -/
theorem exists_perm_apply_eq (a b : Fin (size p)) : ∃ g : SL p, perm p g a = b := by
  let : MulAction.IsPretransitive (SL p) (Point p) :=
    MulAction.isPretransitive_of_is_two_pretransitive
  let e := pointEquiv p
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SL p) (e.symm a) (e.symm b)
  refine ⟨g, ?_⟩
  simpa only [e, ← perm_pointEquiv, Equiv.apply_symm_apply] using congrArg e hg

end
end Capacity.Projective
