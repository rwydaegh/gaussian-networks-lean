import Networks.PackingRepair

/-! Recover the answers by summing repaired projections across anchor labels.
For a forbidden pair, different labels use the anchor edge and equal labels
use the answer edge. The normalized trace is additive in both variables. -/

noncomputable section

namespace Networks.Packing

open Capacity.Edge Expansion.Projection GraphUpper

variable {k n : ℕ}

/-- Group the orthogonal partition by answer. Its ranks add without error. -/
theorem aggregate {B : Type} [Fintype B]
    (R : Fin (k+1) → B → Assignment (Fin n))
    (hsum : (∑ t, ∑ b, (R t b).val) = 1)
    (horth : ∀ t b u c, (t,b) ≠ (u,c) → (R t b).val * (R u c).val = 0) :
    ∃ F : B → Assignment (Fin n),
      (∀ b, (F b).val = ∑ t, (R t b).val) ∧
      (∀ b, rank (F b) = ∑ t, rank (R t b)) ∧
      (∑ b, (F b).val) = 1 ∧
      ∀ b c, b ≠ c → (F b).val * (F c).val = 0 := by
  let F (b : B) : Assignment (Fin n) :=
    ⟨∑ t, (R t b).val, sum_projection (fun t => R t b) Finset.univ
      (fun t _ u _ h => horth t b u b (fun e => h (congrArg Prod.fst e)))⟩
  have hf (b : B) : (F b).val = ∑ t, (R t b).val := rfl
  refine ⟨F, hf, ?_, ?_, ?_⟩
  · intro b
    simp only [rank, tau, hf, Matrix.trace_sum, Finset.sum_div]
  · simp only [hf]
    rw [Finset.sum_comm]
    exact hsum
  · intro b c hbc
    rw [hf, hf, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun u _ => horth t b u c (fun e => hbc (congrArg Prod.snd e))

private theorem transpose_error (R X Y : Assignment (Fin n)) :
    sqNorm (R.val - Y.val * X.val) = sqNorm (R.val - X.val * Y.val) := by
  rw [← sqNorm_transpose (R.val - X.val * Y.val), Matrix.transpose_sub,
    Matrix.transpose_mul, R.property.1, X.property.1, Y.property.1]

/-- Insert an edge product between two contractions. -/
private theorem product_error (R S X Y X' Y' : Assignment (Fin n))
    {K D D' : ℝ} (hD' : 0 ≤ D')
    (hr : sqNorm (R.val - X.val * Y.val) ≤ K * D)
    (hs : sqNorm (S.val - Y'.val * X'.val) ≤ K * D')
    (he : sqNorm (Y.val * Y'.val) ≤ D) :
    overlap R S ≤ 3 * (K + 1) * (D + D') := by
  have h1 := (right_contract (R.val - X.val * Y.val) S).trans hr
  have h2 := (right_contract (X.val * (Y.val * Y'.val)) X').trans
    ((left_contract X _).trans he)
  have h3 := (left_contract X (Y.val * (S.val - Y'.val * X'.val))).trans
    ((left_contract Y _).trans hs)
  have h := sqNorm_three_le ((R.val - X.val * Y.val) * S.val)
    (X.val * (Y.val * Y'.val) * X'.val) (X.val * (Y.val * (S.val - Y'.val * X'.val)))
  rw [show (R.val - X.val * Y.val) * S.val + X.val * (Y.val * Y'.val) * X'.val +
      X.val * (Y.val * (S.val - Y'.val * X'.val)) = R.val * S.val by noncomm_ring] at h
  rw [overlap_eq]
  linarith only [h, h1, h2, h3, hD']

/-- Each forbidden answer pair costs at most a constant times the two local
defects. The source question is charged for all outgoing comparison edges. -/
theorem cross_overlap {K D D' : ℝ}
    (R R' P P' A A' : Fin (k+1) → Assignment (Fin n)) (F F' : Assignment (Fin n))
    (hs : F.val = ∑ t, (R t).val) (hs' : F'.val = ∑ t, (R' t).val)
    (hD' : 0 ≤ D')
    (hr : ∀ t, sqNorm ((R t).val - (P t).val * (A t).val) ≤ K * D)
    (hr' : ∀ t, sqNorm ((R' t).val - (P' t).val * (A' t).val) ≤ K * D')
    (ha : ∀ t u, t ≠ u → sqNorm ((A t).val * (A' u).val) ≤ D)
    (hp : ∀ t, sqNorm ((P t).val * (P' t).val) ≤ D) :
    overlap F F' ≤ (((k+1 : ℕ) : ℝ)^2 * (3 * (K+1))) * (D + D') := by
  have hpair (t u : Fin (k+1)) :
      overlap (R t) (R' u) ≤ 3 * (K + 1) * (D + D') := by
    by_cases h : t = u
    · subst u
      exact product_error (R t) (R' t) (A t) (P t) (A' t) (P' t) hD'
        ((transpose_error _ _ _).trans_le (hr t)) (hr' t) (hp t)
    · exact product_error (R t) (R' u) (P t) (A t) (P' u) (A' u) hD'
        (hr t) ((transpose_error _ _ _).trans_le (hr' u)) (ha t u h)
  calc
    overlap F F' = ∑ t, ∑ u, overlap (R t) (R' u) := by
      simp only [overlap, tau, hs, hs', Matrix.sum_mul, Matrix.mul_sum,
        Matrix.trace_sum, Finset.sum_div]
      rw [Finset.sum_comm]
    _ ≤ ∑ _t : Fin (k+1), ∑ _u : Fin (k+1), 3 * (K + 1) * (D + D') :=
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => hpair t u
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Networks.Packing
