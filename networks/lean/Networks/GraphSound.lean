import Networks.GraphUpper
import Networks.GraphFillers

/-! Apply an arbitrary-projection test to the rounded outcomes in one anchor. -/

noncomputable section

namespace Networks.Graph

open Capacity.Edge Matrix Expansion.Projection GraphUpper

variable {Q V : Type*} [Fintype Q] [Fintype V]

def QuestionTest.penalty (S : QuestionTest Q V) (C L M : ℝ) : ℝ :=
  2 * L + C * ((Fintype.card Q : ℝ) * (2 * M + 8 * (Fintype.card V : ℝ)^2 * L) +
    S.forbidden.card * (3 * (8 * L + 1)))

theorem QuestionTest.penalty_nonneg (S : QuestionTest Q V) {C L M : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    0 ≤ S.penalty C L M := by
  unfold penalty
  positivity

theorem anchor_overlap_of_errors (S : QuestionTest Q V) {u C L M D : ℝ}
    (sound : S.Sound u C) (hC : 0 ≤ C) {n : ℕ} (hn : 0 < n)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (A : Assignment (Fin n)) (P : V → Assignment (Fin n))
    (hleak : ∀ i, sqNorm ((1 - A.val) * (P i).val * A.val) ≤ L * D)
    (hpart : ∀ q, sqNorm (A.val * (∑ i ∈ S.occurrences q, (P i).val) -
        A.val) ≤ M * D)
    (hforb : ∀ e ∈ S.forbidden, sqNorm ((P e.1).val * (P e.2).val) ≤ D) :
    overlap (P S.answer) A ≤ u * rank A + S.penalty C L M * D := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases ha : 0 < tau A.val
  · obtain ⟨c⟩ := GraphCorner.coordinates A.val A.property
    choose F hF hl hr ht using
      fun i : V => GraphCorner.round_in_corner_sides A.property (P i).property c
    let R (i : V) : Assignment (Fin n) := ⟨c.extend (F i), c.extend_projection (hF i)⟩
    have hleft (i : V) : sqNorm ((R i).val - A.val * (P i).val) ≤ 4 * L * D :=
      (hl i).trans (by linarith only [hleak i])
    have hright (i : V) : sqNorm ((R i).val - (P i).val * A.val) ≤ 4 * L * D :=
      (hr i).trans (by linarith only [hleak i])
    have hpartition (q : Q) :
        sqNorm ((∑ i ∈ S.occurrences q, (R i).val) - A.val) ≤
          (2 * M + 8 * (Fintype.card V : ℝ)^2 * L) * D := by
      let E (i : V) := (R i).val - A.val * (P i).val
      have hsum := sqNorm_sum_bound (S.occurrences q) E (fun i _ => hleft i)
      have hc : ((S.occurrences q).card : ℝ) ≤ Fintype.card V := by
        exact_mod_cast (S.occurrences q).card_le_univ
      have hsq : ((S.occurrences q).card : ℝ)^2 ≤ (Fintype.card V : ℝ)^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
      have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hsq
        (by positivity : 0 ≤ 4 * L * D))
      have he :
          (∑ i ∈ S.occurrences q, (R i).val) - A.val =
            (∑ i ∈ S.occurrences q, E i) +
              (A.val * (∑ i ∈ S.occurrences q, (P i).val) - A.val) := by
        simp only [E, Finset.sum_sub_distrib, Matrix.mul_sum]
        abel
      rw [he]
      apply (sqNorm_add_le _ _).trans
      linarith only [hsum', hpart q]
    have hproduct (e : V × V) (he : e ∈ S.forbidden) :
        tau ((R e.1).val * (R e.2).val) ≤ 3 * (8 * L + 1) * D := by
      let i := e.1
      let j := e.2
      let U := ((R i).val - A.val * (P i).val) * (R j).val
      let W := A.val * ((P i).val * ((R j).val - (P j).val * A.val))
      let Z := (A.val * ((P i).val * (P j).val)) * A.val
      have hU : sqNorm U ≤ 4 * L * D :=
        (right_contract _ (R j)).trans (hleft i)
      have hW : sqNorm W ≤ 4 * L * D :=
        (left_contract A _).trans ((left_contract (P i) _).trans (hright j))
      have hZ : sqNorm Z ≤ D :=
        (right_contract _ A).trans ((left_contract A _).trans (hforb e he))
      have heq : (R i).val * (R j).val = U + W + Z := by
        dsimp only [U, W, Z]
        noncomm_ring
      change overlap (R i) (R j) ≤ _
      rw [overlap_eq, heq]
      apply (sqNorm_three_le U W Z).trans
      linarith only [hU, hW, hZ]
    let F' (i : V) : Assignment (Fin c.dim) := ⟨F i, hF i⟩
    have hs := GraphCorner.sound_in_corner S sound c hn ha F'
    change tau (R S.answer).val ≤ u * tau A.val + C *
      ((∑ q : Q, sqNorm ((∑ i ∈ S.occurrences q, (R i).val) - A.val)) +
        ∑ e ∈ S.forbidden, tau ((R e.1).val * (R e.2).val)) at hs
    have hbq := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hpartition q)
    have hbe := Finset.sum_le_sum hproduct
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbq hbe
    have hscaled := mul_le_mul_of_nonneg_left (add_le_add hbq hbe) hC
    have htrace := (abs_le.mp (ht S.answer)).1
    have hover : overlap (P S.answer) A = tau (A.val * (P S.answer).val * A.val) := by
      unfold overlap tau
      rw [Matrix.trace_mul_comm (A.val * (P S.answer).val),
        ← Matrix.mul_assoc, A.property.2, Matrix.trace_mul_comm A.val]
    rw [hover, Expansion.Projection.rank, QuestionTest.penalty]
    linarith only [htrace, hleak S.answer, hs, hscaled]
  · have hs : sqNorm A.val = tau A.val := by rw [sqNorm, A.property.1, A.property.2]
    have hz : tau A.val = 0 := le_antisymm (le_of_not_gt ha) (hs ▸ sqNorm_nonneg _)
    have hAz := GraphFillers.matrix_zero_of_sqNorm_zero A.val (hs.trans hz)
    rw [overlap, Expansion.Projection.rank, hAz, mul_zero]
    simp only [tau, Matrix.trace_zero, zero_div, mul_zero, zero_add]
    exact mul_nonneg (S.penalty_nonneg hC hL hM) hD

end Networks.Graph
