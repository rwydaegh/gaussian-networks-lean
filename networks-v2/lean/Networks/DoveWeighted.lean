import Networks.MatrixBody
import Networks.DoveSyntax

/-! A common quadratic price for nonnegative linear combinations of the recovered rewards. -/

namespace Networks.MatrixBody.System

open Networks.Dove
open scoped BigOperators

variable {d : ℕ} {V J I : Type} [Fintype J] (S : System d V J) {K : Set (Fin d → ℝ)}

/-- The nonnegative-direction hypothesis of the affine reduction. -/
def PositiveStable (K : Set (Fin d → ℝ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ X : V → Mat n, S.Valid X →
    ∀ (s : Fin d → ℝ) (H : ℝ), (∀ j, 0 ≤ s j) → (∀ x ∈ K, ∑ j, s j * x j ≤ H) →
      ∑ j, s j * (X (S.reward j)).trace ≤ n * H + C * (∑ j, s j) * S.defect X

theorem positiveStable_of_stable (hs : S.Stable K) : S.PositiveStable K := by
  obtain ⟨C,hC,h⟩ := hs
  refine ⟨C,hC,fun n hn X hx s H hs hH => ?_⟩
  simpa only [fun j => abs_of_nonneg (hs j)] using h n hn X hx s H hH

/-- Combine the dimension, defect and coordinate reward estimates in ambient trace
units. The same constant works for every nonnegative supporting direction. -/
theorem weighted_rank_bound (hs : S.PositiveStable K) (n m : I → ℕ) (e : I → ℝ)
    (X : ∀ i, V → Mat (m i)) (hx : ∀ i, S.Valid (X i)) (R : I → Fin d → ℝ)
    (hdim : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, 3 * (m i : ℝ) ≤ (n i : ℝ) + C * (e i)^2)
    (herr : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, S.defect (X i) ≤ C * (e i)^2)
    (hr : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, R i j ≤ (X i (S.reward j)).trace + C * (e i)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (s : Fin d → ℝ) (H : ℝ), (∀ j, 0 ≤ s j) → 0 ≤ H →
      H ≤ ∑ j, s j → (∀ x ∈ K, ∑ j, s j * x j ≤ H) →
      ∑ j, s j * R i j ≤ H / 3 * n i + C * (∑ j, s j) * (e i)^2 := by
  classical
  obtain ⟨Cstable, hCstable, stable⟩ := hs
  obtain ⟨Cdim, hCdim, dim⟩ := hdim
  obtain ⟨Cerr, hCerr, err⟩ := herr
  choose Ccoord hCcoord coord using hr
  let Creward := ∑ j, Ccoord j
  have hCreward : 0 ≤ Creward := Finset.sum_nonneg fun j _ => hCcoord j
  have hcoord_le (j : Fin d) : Ccoord j ≤ Creward :=
    Finset.single_le_sum (fun k _ => hCcoord k) (Finset.mem_univ j)
  refine ⟨Creward + Cstable * Cerr + Cdim / 3, by positivity, ?_⟩
  intro i s H hsnonneg hH hHsum hsupport
  let total := ∑ j, s j
  have htotal : 0 ≤ total := Finset.sum_nonneg fun j _ => hsnonneg j
  have hdefect : 0 ≤ S.defect (X i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstable :
      ∑ j, s j * (X i (S.reward j)).trace ≤
        (m i : ℝ) * H + Cstable * total * S.defect (X i) := by
    rcases Nat.eq_zero_or_pos (m i) with hzero | hpos
    · have : IsEmpty (Fin (m i)) := by rw [hzero]; infer_instance
      have htrace (j : Fin d) : (X i (S.reward j)).trace = 0 := by simp [Matrix.trace]
      simp only [htrace, mul_zero, Finset.sum_const_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hH)
        (mul_nonneg (mul_nonneg hCstable htotal) hdefect)
    · exact stable (m i) hpos (X i) (hx i) s H hsnonneg hsupport
  have hreward : ∑ j, s j * R i j ≤
      (∑ j, s j * (X i (S.reward j)).trace) + total * Creward * (e i)^2 := by
    calc
      _ ≤ ∑ j, (s j * (X i (S.reward j)).trace + s j * Creward * (e i)^2) := by
        apply Finset.sum_le_sum
        intro j _
        have hj := (coord j i).trans (add_le_add_right
          (mul_le_mul_of_nonneg_right (hcoord_le j) (sq_nonneg (e i))) _)
        simpa only [mul_add, ← mul_assoc] using mul_le_mul_of_nonneg_left hj (hsnonneg j)
      _ = _ := by simp only [total, Finset.sum_add_distrib, Finset.sum_mul]
  have hdim' : (m i : ℝ) * H ≤ H / 3 * n i + total * (Cdim / 3) * (e i)^2 := by
    have hscaled := mul_le_mul_of_nonneg_left (dim i) (show 0 ≤ H / 3 by positivity)
    have hcap := mul_le_mul_of_nonneg_right (show H ≤ total from hHsum)
      (show 0 ≤ (Cdim / 3) * (e i)^2 by positivity)
    linarith only [hscaled, hcap]
  have herr' := mul_le_mul_of_nonneg_left (err i) (mul_nonneg hCstable htotal)
  change ∑ j, s j * R i j ≤ H / 3 * n i +
    (Creward + Cstable * Cerr + Cdim / 3) * total * (e i)^2
  linarith only [hreward, hstable, hdim', herr']

#print axioms weighted_rank_bound

end Networks.MatrixBody.System
