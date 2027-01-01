import Networks.GraphSound
import Networks.GraphLower
import Networks.Combined

/-! The fixed scalar core and its relay extension from a finite question test. -/

noncomputable section

namespace Networks.Graph

open CoreScore Expansion.Projection

variable {Q V : Type} [Fintype Q] [Fintype V]

def QuestionTest.anchorPenalty (S : QuestionTest Q V) (C : ℝ) : ℝ :=
  S.penalty C (10 * (Count V : ℝ)^2 + 16) (2 + 2 * (Count V : ℝ)^2)

theorem QuestionTest.anchorPenalty_nonneg (S : QuestionTest Q V) {C : ℝ}
    (hC : 0 ≤ C) : 0 ≤ S.anchorPenalty C := by
  apply S.penalty_nonneg hC <;> positivity

theorem anchorBound (S : QuestionTest Q V) {u C : ℝ}
    (sound : S.Sound u C) (hC : 0 ≤ C) :
    AnchorBound (layout S.question S.answer S.forbidden) u (S.anchorPenalty C) := by
  intro n hn Y t
  change overlap (occurrenceAssignment S Y t S.answer) (anchorAssignment Y t) ≤
    u * rank (anchorAssignment Y t) + S.anchorPenalty C * graphResidual S Y
  apply anchor_overlap_of_errors S sound hC hn
    (Expansion.Projection.residual_nonneg id _ Y)
  · positivity
  · positivity
  · exact occurrence_leakage S Y t
  · exact question_completeness S Y t
  · rintro ⟨i, j⟩ hij
    exact forbidden_product S Y t i j hij

/-- The factor of the readout rank comes from one equally sized anchor
for each readout. The test itself is the only input to the graph argument. -/
theorem fixed_pair (S : QuestionTest Q V) {u C : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hnc : ¬ IsComputableReal u)
    (hC : 0 ≤ C) (sound : S.Sound u C) (witnesses : S.ExactApproaches u)
    (comparison : ComparisonWindow (layout S.question S.answer S.forbidden) u) :
    ∃ (l : Links) (a b : Split) (m : ℕ)
      (A : Parity.Gains m (Sender (Clique Q V) (Anchor V))),
      Combined.FixedPair (Fintype.card (Clique Q V))
        (Combined.users (Clique Q V) (Anchor V)) m u a b
        (channel (layout S.question S.answer S.forbidden) l a b) A
        (Fintype.card (Anchor V)) := by
  have : Nonempty V := ⟨S.answer⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hN : 1 < Fintype.card (Anchor V) := by
    change 1 < Fintype.card (Fin (Count V))
    rw [Fintype.card_fin]
    change 1 < Fintype.card V + 1
    omega
  exact Combined.fixed_pair _ hN hu hu1 hnc (S.anchorPenalty_nonneg hC)
    (anchorBound S sound hC) (approaches S hu hu1 witnesses) comparison

end Networks.Graph

#print axioms Networks.Graph.anchorBound
#print axioms Networks.Graph.approaches
#print axioms Networks.Graph.fixed_pair
