import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
The uniform cost of combining the scalar estimates for the local pair
and its incoming interferers. The bound depends only on the degree and
the single-pair constant.
-/

noncomputable section

namespace Networks.Heat.Split

def faintCost (Δ : ℕ) (C : ℝ) : ℝ := ((Δ : ℝ) + 1)^2 * (C + 4) + 1

theorem faintCost_pos (Δ : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 < faintCost Δ C := by
  unfold faintCost
  positivity

private theorem share {m M C s ξ D d e w f : ℝ}
    (hm0 : 0 ≤ m) (hm : m ≤ M) (hM : 1 ≤ M)
    (hC : 0 ≤ C) (hs : 0 < s) (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hD : 0 ≤ D)
    (hms : m * s ≤ 1 / 6) (hd : 0 ≤ d) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hf : f ≤ C * (m * s * (d + w + m * s * e + D)) ∨
      f ≤ 4 * (m * s * ξ * (e + w))) :
    f ≤ M ^ 2 * (C + 4) * s * (d + w + (s + ξ) * e) + C * D := by
  let v := d + w + (s + ξ) * e
  have hv : 0 ≤ v := by unfold v; positivity
  have hM0 : 0 ≤ M := hm0.trans hm
  rcases hf with h | h
  · have hpart : d + w + m * s * e ≤ M * v := by
      unfold v
      rw [mul_add M, ← mul_assoc M (s + ξ)]
      exact add_le_add (le_mul_of_one_le_left (by positivity) hM)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hm (le_add_of_nonneg_right hξ) hs.le hM0) he)
    have hsingle : m * s * D ≤ D :=
      mul_le_of_le_one_left hD (by linarith only [hms])
    have hcoef : m * M * C ≤ M ^ 2 * (C + 4) := by
      rw [sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hm hM0)
        (le_add_of_nonneg_right (by norm_num)) hC (by positivity)
    refine h.trans ?_
    rw [mul_add (m * s)]
    calc
      _ ≤ C * (m * s * (M * v) + D) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hpart (by positivity)) hsingle) hC
      _ = m * M * C * s * v + C * D := by ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef hs.le) hv) _
  · have hpart : ξ * (e + w) ≤ v := by
      unfold v
      linarith only [hd, mul_nonneg hs.le he, mul_le_of_le_one_left hw hξ1]
    have hcoef : m * 4 ≤ M ^ 2 * (C + 4) := by
      have hm' : m ≤ M ^ 2 := by rw [sq]; exact hm.trans (le_mul_of_one_le_right hM0 hM)
      exact mul_le_mul hm' (le_add_of_nonneg_left hC) (by norm_num) (sq_nonneg _)
    refine h.trans ?_
    calc
      _ = m * 4 * s * (ξ * (e + w)) := by ring
      _ ≤ M ^ 2 * (C + 4) * s * v :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcoef hs.le) hpart (by positivity) (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hC hD)

/-- A single degree-dependent coefficient covers both kinds of link.
The dependence penalty D is paid only once outside the sum. -/
theorem budget {ι : Type} [Fintype ι] {Δ : ℕ} {C s ξ D : ℝ}
    (hC : 0 ≤ C) (hs : 0 < s) (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hD : 0 ≤ D)
    (hm : (Fintype.card ι : ℝ) ≤ (Δ : ℝ) + 1)
    (hms : (Fintype.card ι : ℝ) * s ≤ 1 / 6)
    (d e w f : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, (f i ≤ C * (((Fintype.card ι : ℝ) * s) *
      (d i + w i + ((Fintype.card ι : ℝ) * s) * e i + D))) ∨
      (f i ≤ 4 * (((Fintype.card ι : ℝ) * s * ξ) * (e i + w i)))) :
    D + (∑ i, f i) ≤ faintCost Δ C * (s * (∑ i, (d i + w i + (s + ξ) * e i)) + D) := by
  have hM : 1 ≤ (Δ : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    share (Nat.cast_nonneg _) hm hM hC hs hξ hξ1 hD hms (hd i) (he i) (hw i) (hf i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hm' : (Fintype.card ι : ℝ) ≤ ((Δ : ℝ) + 1)^2 := by
    rw [sq]
    exact hm.trans (le_mul_of_one_le_right (by positivity) hM)
  have hcoef := mul_le_mul hm' (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 4))
    hC (sq_nonneg _)
  have hpos : 0 ≤ s * (∑ i, (d i + w i + (s + ξ) * e i)) :=
    mul_nonneg hs.le (Finset.sum_nonneg fun i _ =>
      add_nonneg (add_nonneg (hd i) (hw i)) (mul_nonneg (add_nonneg hs.le hξ) (he i)))
  unfold faintCost
  linarith only [hsum, mul_le_mul_of_nonneg_right hcoef hD, hpos]

end Networks.Heat.Split
