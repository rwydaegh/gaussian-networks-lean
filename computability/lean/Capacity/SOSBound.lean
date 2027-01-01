import Capacity.SLGenerators
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-! A finite integer coefficient table bounds the rational residual, including
when several rows contribute to the same group element. -/

namespace Capacity.SOSBound

open SLGenerators
open scoped MonoidAlgebra

theorem bound {ι : Type*} [Fintype ι] (g : ι → SLZ) (c : ι → ℤ)
    (D : ℚ) (hd : 0 < D)
    (hw : ∀ i, ∃ w : List SLZ, w.prod = g i ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
    (ha : ∑ i, c i = 0)
    (hn : ((∑ i, |c i| : ℤ) : ℚ) ≤ (9 / 400 : ℚ) * D) :
    let r : ℚ[SLZ] := ∑ i, MonoidAlgebra.single (g i) ((c i : ℚ) / D)
    (∀ x ∈ r.coeff.support, ∃ w : List SLZ, w.prod = x ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S) ∧
    (∑ x ∈ r.coeff.support, r.coeff x = 0) ∧
    (∑ x ∈ r.coeff.support, |r.coeff x| ≤ (9 / 400 : ℚ)) := by
  classical
  let r : ℚ[SLZ] := ∑ i, MonoidAlgebra.single (g i) ((c i : ℚ) / D)
  let A := Finset.univ.image g
  let entry (i : ι) (x : SLZ) : ℚ := if g i = x then (c i : ℚ) / D else 0
  have coeff_eq (x : SLZ) : r.coeff x = ∑ i, entry i x := by
    simp only [r, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, entry]
  have at_image (i : ι) : g i ∈ A := Finset.mem_image_of_mem g (Finset.mem_univ i)
  have support_subset : r.coeff.support ⊆ A := by
    intro x hx
    by_contra h
    apply Finsupp.mem_support_iff.mp hx
    rw [coeff_eq]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
    intro hix
    exact h (hix ▸ at_image i)
  change (∀ x ∈ r.coeff.support, _) ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (support_subset hx)
    exact hw i
  · calc
      ∑ x ∈ r.coeff.support, r.coeff x = ∑ x ∈ A, r.coeff x :=
        Finset.sum_subset support_subset fun x _ hx => Finsupp.notMem_support_iff.mp hx
      _ = ∑ i, ∑ x ∈ A, entry i x := by simp only [coeff_eq]; exact Finset.sum_comm
      _ = ∑ i, (c i : ℚ) / D := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single_of_mem (g i) (at_image i)]
        · simp [entry]
        · intro x _ hx
          exact ite_eq_right (Ne.symm hx)
      _ = 0 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Int.cast_sum, ha, Int.cast_zero, zero_mul]
  · calc
      ∑ x ∈ r.coeff.support, |r.coeff x| = ∑ x ∈ A, |r.coeff x| :=
        Finset.sum_subset support_subset fun x _ hx => by
          rw [Finsupp.notMem_support_iff.mp hx, abs_zero]
      _ ≤ ∑ x ∈ A, ∑ i, |entry i x| := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [coeff_eq]
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ x ∈ A, |entry i x| := Finset.sum_comm
      _ = ∑ i, ((|c i| : ℤ) : ℚ) / D := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single_of_mem (g i) (at_image i)]
        · simp [entry, abs_div, abs_of_pos hd]
        · intro x _ hx
          simp [entry, Ne.symm hx]
      _ ≤ (9 / 400 : ℚ) := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Int.cast_sum]
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ hd).mpr hn

end Capacity.SOSBound
