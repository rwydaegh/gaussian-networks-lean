import Networks.Expansion

/-! Zero overlap gives exact orthogonality for the fresh filler blocks. -/

noncomputable section

namespace Networks.GraphFillers

open Matrix Capacity.Edge Networks.Expansion.Projection

variable {n : Type} [Fintype n]

/-- Normalized Frobenius norm is definite in a nonempty coordinate space. -/
theorem matrix_zero_of_sqNorm_zero [Nonempty n] (M : Matrix n n ℝ)
    (h : sqNorm M = 0) : M = 0 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hs : (∑ i : n, ∑ j : n, M j i * M j i) = 0 := by
    simp only [sqNorm, tau, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply] at h
    exact (div_eq_zero_iff.mp h).resolve_right hn
  have hi : ∀ i : n, (∑ j : n, M j i * M j i) = 0 := by
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (M j i))).mp hs
      i (Finset.mem_univ i)
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_self_nonneg (M i j))).mp (hi j) i (Finset.mem_univ i)
  simpa using hij

/-- Vanishing normalized overlap of projections means their product is zero. -/
theorem product_zero_of_overlap [DecidableEq n] [Nonempty n]
    (P Q : Assignment n) (h : overlap P Q = 0) : P.val * Q.val = 0 := by
  apply matrix_zero_of_sqNorm_zero
  simpa only [← overlap_eq] using h

theorem overlap_symm (P Q : Assignment n) : overlap P Q = overlap Q P := by
  unfold overlap tau
  rw [Matrix.trace_mul_comm]

end Networks.GraphFillers
