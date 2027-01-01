import Networks.GraphUpper

/-! Spectral rounding for the packing construction in the original matrix dimension. -/

noncomputable section

namespace Networks.Packing

open Expansion.Projection Capacity.Edge

/-- Round the compression of `P` to an exact projection supported in `A`.
Both one-sided errors are measured in the ambient normalized squared norm. -/
theorem compress {n : ℕ} (_hn : 0 < n) (A P : Assignment (Fin n)) :
    ∃ R : Assignment (Fin n), A.val * R.val = R.val ∧ R.val * A.val = R.val ∧
      sqNorm (R.val - A.val * P.val) ≤ 4 * sqNorm ((1 - A.val) * P.val * A.val) ∧
      sqNorm (R.val - P.val * A.val) ≤ 4 * sqNorm ((1 - A.val) * P.val * A.val) := by
  obtain ⟨c⟩ := GraphCorner.coordinates A.val A.property
  obtain ⟨F, hF, hl, hr, _⟩ := GraphCorner.round_in_corner_sides A.property P.property c
  exact ⟨⟨c.extend F, c.extend_projection hF⟩, c.support_left F, c.support_right F, hl, hr⟩

/-- If `P` is nearly supported in `A`, its rounded compression is close to `P` itself. -/
theorem compress_close {n : ℕ} (hn : 0 < n) (A P : Assignment (Fin n)) :
    ∃ R : Assignment (Fin n), A.val * R.val = R.val ∧ R.val * A.val = R.val ∧
      sqNorm (R.val - P.val) ≤ 10 * sqNorm ((1 - A.val) * P.val) := by
  obtain ⟨R, hl, hr, hs, _⟩ := compress hn A P
  refine ⟨R, hl, hr, ?_⟩
  have hc := GraphUpper.right_contract ((1 - A.val) * P.val) A
  have ht := GraphUpper.sqNorm_sub_le (R.val - A.val * P.val) ((1 - A.val) * P.val)
  rw [show R.val - A.val * P.val - (1 - A.val) * P.val = R.val - P.val by
    rw [sub_mul, one_mul, sub_sub_sub_cancel_right]] at ht
  linarith only [ht, hs, hc]

private theorem rank_le_supported {n : ℕ} (W R : Assignment (Fin n)) :
    rank W ≤ rank R + sqNorm ((1 - R.val) * W.val) := by
  have hr (U : Assignment (Fin n)) : rank U = sqNorm U.val := by
    rw [sqNorm, U.property.1, U.property.2, rank]
  rw [hr W, hr R, GraphUpper.orthogonal_split R W.val]
  exact add_le_add_left (GraphUpper.right_contract R.val W) _

/-- Changing a projection costs at most its squared distance in normalized rank. -/
theorem rank_change {n : ℕ} (P Q : Assignment (Fin n)) :
    |rank P - rank Q| ≤ sqNorm (P.val - Q.val) := by
  have h (W R : Assignment (Fin n)) : rank W - rank R ≤ sqNorm (W.val - R.val) := by
    have hs := rank_le_supported W R
    rw [show (1 - R.val) * W.val = (W.val - R.val) * W.val by
      rw [sub_mul, one_mul, sub_mul, W.property.2]] at hs
    linarith only [hs, GraphUpper.right_contract (W.val - R.val) W]
  refine abs_sub_le_iff.mpr ⟨h P Q, ?_⟩
  simpa only [← neg_sub P.val Q.val, GraphUpper.sqNorm_neg] using h Q P

/-- The two support errors at a readout and the error in the repaired product
control its excess rank. Every error enters through a squared norm. -/
theorem rank_readout {n : ℕ} (W A P R : Assignment (Fin n)) :
    rank W ≤ rank R + 3 * (sqNorm ((1 - A.val) * W.val) +
      sqNorm ((1 - P.val) * W.val) + sqNorm (R.val - P.val * A.val)) := by
  refine (rank_le_supported W R).trans (add_le_add_right ?_ _)
  have h := GraphUpper.sqNorm_three_le (P.val * ((1 - A.val) * W.val))
    ((1 - P.val) * W.val) (-((R.val - P.val * A.val) * W.val))
  rw [show P.val * ((1 - A.val) * W.val) + (1 - P.val) * W.val +
    -((R.val - P.val * A.val) * W.val) = (1 - R.val) * W.val by noncomm_ring,
    GraphUpper.sqNorm_neg] at h
  linarith only [h, GraphUpper.left_contract P ((1 - A.val) * W.val),
    GraphUpper.right_contract (R.val - P.val * A.val) W]

end Networks.Packing
