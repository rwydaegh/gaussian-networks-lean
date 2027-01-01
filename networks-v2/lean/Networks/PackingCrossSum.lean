import Networks.PackingBase

/-! Sum the recovered forbidden products across all question pairs.
Only the number of colours and the two directed degree bounds enter the cost. -/

noncomputable section
namespace Networks.Packing.Test

open Expansion.Projection
open scoped Classical

variable {Q : Type} {A : Q → Type} {k n d : ℕ}

private theorem endpoint_sum [Fintype Q] (H : Finset (Q × Q)) (endpt : Q × Q → Q)
    (hd : ∀ x, (H.filter fun e => endpt e = x).card ≤ d)
    (D : Q → ℝ) (hD : ∀ x, 0 ≤ D x) :
    (∑ e ∈ H, D (endpt e)) ≤ (d : ℝ) * ∑ x, D x := by
  rw [← Finset.sum_fiberwise' H endpt D, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd x) (hD x)

/-- A question occurs in at most d comparisons at either endpoint, with at
most k² forbidden answer pairs in each comparison. -/
theorem loss_le_of_pairs [Fintype Q] [∀ x, Fintype (A x)] (S : Test Q A k)
    (h : S.Degree d) (F : ∀ x, A x → Assignment (Fin n)) (D : Q → ℝ)
    (hD : ∀ x, 0 ≤ D x) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ x y, (x,y) ∈ S.H → ∀ a b, (a,b) ∈ S.forbidden x y →
      overlap (F x a) (F y b) ≤ C * (D x + D y)) :
    S.loss F ≤ ((k : ℝ)^2 * C * (2 * d)) * ∑ x, D x := by
  have hc (x : Q) : Fintype.card (A x) ≤ k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (S.color x) (S.injective x)
  have hc' (x y : Q) : ((S.forbidden x y).card : ℝ) ≤ (k : ℝ)^2 := by
    have hu := Finset.card_le_univ (S.forbidden x y)
    rw [Fintype.card_prod] at hu
    rw [pow_two]
    exact_mod_cast hu.trans (Nat.mul_le_mul (hc x) (hc y))
  have hs : (∑ e ∈ S.H, (D e.1 + D e.2)) ≤ (2 * (d : ℝ)) * ∑ x, D x := by
    rw [Finset.sum_add_distrib, mul_assoc, two_mul]
    exact add_le_add (endpoint_sum S.H Prod.fst h.1 D hD)
      (endpoint_sum S.H Prod.snd h.2 D hD)
  unfold loss
  rw [mul_assoc ((k : ℝ)^2 * C)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg _) hC))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨x,y⟩ hxy => ?_
  change (∑ p ∈ S.forbidden x y, overlap (F x p.1) (F y p.2)) ≤
    (k : ℝ)^2 * C * (D x + D y)
  calc
    _ ≤ ∑ _p ∈ S.forbidden x y, C * (D x + D y) :=
      Finset.sum_le_sum fun p hmem => hp x y hxy p.1 p.2 hmem
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc ((k : ℝ)^2)]
      exact mul_le_mul_of_nonneg_right (hc' x y) (mul_nonneg hC (add_nonneg (hD x) (hD y)))

end Networks.Packing.Test
