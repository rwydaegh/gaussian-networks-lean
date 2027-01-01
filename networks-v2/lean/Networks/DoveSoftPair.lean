import Networks.DoveBoolean
import Networks.GraphCorner

/-! Spectral rounding for a Boolean separation question with a nonzero forbidden product. -/

namespace Networks.Dove

noncomputable section

open Capacity.Edge Matrix
open scoped Matrix

variable {d : ℕ}

private theorem projection_iff_isProjection {P : Mat d} :
    Projection P ↔ IsProjection P := by
  constructor
  · intro h
    exact ⟨by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using h.selfAdjoint, h.idempotent⟩
  · intro h
    exact ⟨by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using h.1, h.2⟩

private theorem sqNorm_right_contract (M : Mat d) {Y : Mat d} (hY : IsProjection Y) :
    sqNorm (M * Y) ≤ sqNorm M := by
  have he (Z : Mat d) (hZ : IsProjection Z) : sqNorm (M * Z) = tau (Mᵀ * M * Z) := by
    unfold sqNorm tau
    rw [transpose_mul, hZ.1, mul_assoc Z, trace_mul_comm Z]
    rw [← mul_assoc Mᵀ, mul_assoc (Mᵀ * M), hZ.2]
  have hs : sqNorm (M * Y) + sqNorm (M * (1 - Y)) = sqNorm M := by
    rw [he Y hY, he _ (complement_projection _ hY), show sqNorm M = tau (Mᵀ * M) from rfl]
    simp only [tau, ← add_div, ← trace_add, ← mul_add]
    rw [show Y + (1 - Y) = 1 by abel, mul_one]
  exact (le_add_of_nonneg_right (Expansion.Projection.sqNorm_nonneg _)).trans_eq hs

private theorem sqNorm_neg_eq (M : Mat d) : sqNorm (-M) = sqNorm M := by
  simp [sqNorm]

private theorem round_disjoint {P Q : Mat d} (hP : IsProjection P) (hQ : IsProjection Q) :
    ∃ F, IsProjection F ∧ F * Q = 0 ∧ sqNorm (P - F) ≤ 10 * sqNorm (P * Q) := by
  have hA := complement_projection Q hQ
  obtain ⟨c⟩ := GraphCorner.coordinates (1 - Q) hA
  obtain ⟨F, hF, _, hside, _⟩ := GraphCorner.round_in_corner_sides hA hP c
  have hleak : sqNorm ((1 - (1 - Q)) * P * (1 - Q)) ≤ sqNorm (P * Q) := by
    rw [sub_sub_cancel, ← GraphCorner.sqNorm_transpose (P * Q), transpose_mul, hP.1, hQ.1]
    exact sqNorm_right_contract (Q * P) hA
  have hsupport : c.extend F - c.extend F * Q = c.extend F := by
    simpa only [mul_sub, mul_one] using c.support_right F
  refine ⟨c.extend F, c.extend_projection hF, sub_eq_self.mp hsupport, ?_⟩
  have htri := GraphCorner.sqNorm_sub_le (P - P * (1 - Q)) (c.extend F - P * (1 - Q))
  rw [show (P - P * (1 - Q)) - (c.extend F - P * (1 - Q)) = P - c.extend F by abel,
    show P - P * (1 - Q) = P * Q by noncomm_ring] at htri
  linarith only [htri, hside, hleak]

/-- A separation test with small forbidden product admits a simultaneous
measurement whose readings have bounded squared errors. -/
theorem joint_separate_approx {P Q : Mat d} (hP : Projection P) (hQ : Projection Q)
    (flip : Bool) :
    ∃ J : Joint (Bool × Bool) d, ∀ b : Bool, ∀ o : Bool × Bool,
      sqNorm ((if b then Q else P) * J.Y o -
        (if (if b then o.2 else if o.2 then flip else o.1) then J.Y o else 0)) ≤
      64 * sqNorm ((if flip then 1 - P else P) * Q) := by
  let X : Mat d := if flip then 1 - P else P
  have hP' := projection_iff_isProjection.mp hP
  have hX : IsProjection X := by
    cases flip
    · exact hP'
    · exact complement_projection P hP'
  obtain ⟨F, hF, hFQ, hdist⟩ := round_disjoint hX (projection_iff_isProjection.mp hQ)
  let A : Mat d := if flip then 1 - F else F
  have hA : Projection A := by
    apply projection_iff_isProjection.mpr
    cases flip
    · exact hF
    · exact complement_projection F hF
  have hAQ : (if flip then 1 - A else A) * Q = 0 := by
    cases flip <;> simpa [A] using hFQ
  have hnear : sqNorm (P - A) ≤ 10 * sqNorm (X * Q) := by
    cases flip
    · exact hdist
    · change sqNorm (P - (1 - F)) ≤ _
      rw [show P - (1 - F) = -((1 - P) - F) by abel, sqNorm_neg_eq]
      exact hdist
  obtain ⟨J, ha, hq⟩ := joint_separate hA hQ flip hAQ
  refine ⟨J, fun b o => ?_⟩
  have hnonneg : 0 ≤ sqNorm (X * Q) := Expansion.Projection.sqNorm_nonneg _
  cases b
  · change sqNorm (P * J.Y o - (if (if o.2 then flip else o.1) then J.Y o else 0)) ≤ _
    rw [← ha o, ← sub_mul]
    exact (sqNorm_right_contract _ (projection_iff_isProjection.mp (J.proj o))).trans
      (hnear.trans (by linarith only [hnonneg]))
  · change sqNorm (Q * J.Y o - (if o.2 then J.Y o else 0)) ≤ _
    rw [← hq o, sub_self]
    rw [show sqNorm (0 : Mat d) = 0 by simp [sqNorm, tau]]
    exact mul_nonneg (by norm_num) hnonneg

#print axioms joint_separate_approx

end
end Networks.Dove
