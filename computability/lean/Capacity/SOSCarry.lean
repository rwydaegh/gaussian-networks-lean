import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Rat.Cast.Lemmas

/-! Reindexing rational group algebra coefficients at equal adjacent basis elements. -/
namespace Capacity.SOSCarry

open scoped BigOperators MonoidAlgebra

/-- Transferring each nonzero carry to an index with the same basis element
preserves the group algebra sum. -/
theorem carry {ι G : Type*} [Fintype ι] [Group G]
    (g : ι → G) (c d : ι → ℤ) (σ : Equiv.Perm ι) (D : ℚ)
    (h : ∀ i, d i ≠ 0 → g i = g (σ i)) :
    (∑ i, MonoidAlgebra.single (g i) ((c i : ℚ) / D) : ℚ[G]) =
      ∑ i, MonoidAlgebra.single (g i) (((c i + d (σ.symm i) - d i : ℤ) : ℚ) / D) := by
  have hreindex :
      (∑ i, MonoidAlgebra.single (g i) ((d (σ.symm i) : ℚ) / D) : ℚ[G]) =
        ∑ i, MonoidAlgebra.single (g i) ((d i : ℚ) / D) := by
    rw [← Equiv.sum_comp σ (fun i => MonoidAlgebra.single (g i) ((d (σ.symm i) : ℚ) / D))]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.symm_apply_apply]
    by_cases hi : d i = 0
    · simp [hi]
    · rw [h i hi]
  simp only [Int.cast_sub, Int.cast_add, sub_div, add_div, MonoidAlgebra.single_sub,
    MonoidAlgebra.single_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hreindex,
    add_sub_cancel_right]

/-- Successor on the cyclic index set, with predecessor as its inverse. -/
def next : Equiv.Perm (Fin 14641) where
  toFun i := ⟨(i.val + 1) % 14641, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.val + 14640) % 14641, Nat.mod_lt _ (by decide)⟩
  left_inv i := by
    apply Fin.ext
    change ((i.val + 1) % 14641 + 14640) % 14641 = i.val
    rw [Nat.mod_add_mod, Nat.add_assoc, show 1 + 14640 = 14641 by rfl, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext
    change ((i.val + 14640) % 14641 + 1) % 14641 = i.val
    rw [Nat.mod_add_mod, Nat.add_assoc, show 14640 + 1 = 14641 by rfl, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]

theorem next_val (i : Fin 14641) : (next i).val = (i.val + 1) % 14641 := rfl

theorem next_symm_val (i : Fin 14641) :
    (next.symm i).val = (i.val + 14640) % 14641 := rfl

end Capacity.SOSCarry
