import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite averages for the linear-system game simulation. -/

namespace Capacity.LIN

open scoped BigOperators

/-- A test of arity one or four has the same average after padding to four slots. -/
theorem arity_expect {m : ℕ} (hm : m = 1 ∨ m = 4) (f : Fin m → ℝ) :
    (𝔼 i, f i) = (𝔼 j : Fin 4, f ⟨j.val % m, Nat.mod_lt _ (by omega)⟩) := by
  rcases hm with rfl | rfl
  · have hf (i : Fin 1) : f i = f 0 := congrArg f (Subsingleton.elim _ _)
    simp only [hf, Fintype.expect_const]
  · have hmod (j : Fin 4) : (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simp only [hmod]

/-- Normalize the sum of loss traces after duplicating the four slots for two roles. -/
theorem average_loss {X : Type} [Fintype X] {n k : ℕ} (hk : 0 < k)
    (e : X ≃ Fin n) (hn : 0 < n) (f : X → Fin 4 → ℝ) :
    (∑ i : Fin n, ∑ j : Fin 4, ((k : ℝ) - (k : ℝ) * f (e.symm i) j)) /
      ((k : ℝ) * ((n * 4 * 2 : ℕ) : ℝ)) = (1 - 𝔼 x, 𝔼 j, f x j) / 2 := by
  rw [Fintype.expect_equiv e (fun x => 𝔼 j, f x j)
    (fun i => 𝔼 j, f (e.symm i) j) (fun x => by rw [e.symm_apply_apply])]
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.expect_eq_sum_div_card, Nat.cast_mul, Nat.cast_ofNat]
  simp_rw [← Finset.sum_div]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

end Capacity.LIN
