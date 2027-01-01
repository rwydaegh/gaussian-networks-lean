import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! A sum inequality for a supermodular set function on a bounded-multiplicity cover. -/

namespace Networks.Heat

open scoped BigOperators Classical

variable {ι R : Type*} [Fintype ι] [Fintype R]

theorem sum_cover_le (s : R → Finset ι) (D : ℕ)
    (hcover : ∀ i, (Finset.univ.filter fun r => i ∈ s r).card ≤ D)
    (f : Finset ι → ℝ) (h0 : f ∅ = 0) (hpos : ∀ i, 0 ≤ f {i})
    (hmod : ∀ a b, f a + f b ≤ f (a ∪ b) + f (a ∩ b)) :
    (∑ r, f (s r)) ≤ (D : ℝ) * f Finset.univ := by
  have h (t : Finset ι) : (∑ r, f (s r ∩ t)) ≤ (D : ℝ) * f t := by
    induction t using Finset.induction_on with
    | empty => simp [h0]
    | insert i t hi ih =>
      have hinc : 0 ≤ f (insert i t) - f t := by
        have h := hmod {i} t
        have he : ({i} : Finset ι) ∩ t = ∅ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false]
          rintro ⟨rfl, hx⟩
          exact hi hx
        rw [he, h0, Finset.singleton_union] at h
        linarith [hpos i]
      have hlocal (r : R) : f (s r ∩ insert i t) ≤ f (s r ∩ t) +
          if i ∈ s r then f (insert i t) - f t else 0 := by
        by_cases hir : i ∈ s r
        · have hunion : s r ∩ insert i t ∪ t = insert i t := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
            by_cases hx : x = i
            · subst x
              simp [hir]
            · simp [hx]
          have hinter : (s r ∩ insert i t) ∩ t = s r ∩ t := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            tauto
          have h := hmod (s r ∩ insert i t) t
          rw [hunion, hinter] at h
          rw [ite_eq_left hir]
          linarith
        · have he : s r ∩ insert i t = s r ∩ t := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            by_cases hx : x = i
            · subst x
              simp [hir]
            · simp [hx]
          simp [he, hir]
      calc
        _ ≤ (∑ r, f (s r ∩ t)) +
            ∑ r : R, if i ∈ s r then f (insert i t) - f t else 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun r _ => hlocal r
        _ ≤ (D : ℝ) * f t + (D : ℝ) * (f (insert i t) - f t) := by
          apply add_le_add ih
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcover i) hinc
        _ = _ := by ring
  simpa using h Finset.univ

end Networks.Heat
