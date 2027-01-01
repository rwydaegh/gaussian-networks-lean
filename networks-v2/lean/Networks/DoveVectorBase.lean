import Networks.GraphInput

/-! A finite question test with several selected occurrences and a common
price for nonnegative supporting directions. -/

namespace Networks.Graph.QuestionTest

open Expansion.Projection

variable {Q V : Type} [Fintype Q] [Fintype V] {d : ℕ} (S : QuestionTest Q V)
    (b : Fin d → V) (B : Set (Fin d → ℝ))

def VectorApproaches : Prop :=
  ∀ x ∈ B, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ F : V → Assignment (Fin n),
    (∀ q, ∑ i ∈ S.occurrences q, (F i).val = 1) ∧
    (∀ i j, S.question i = S.question j → i ≠ j → (F i).val * (F j).val = 0) ∧
    S.defect F < ε ∧ (∀ j, |rank (F (b j)) - x j / 3| < ε)

def VectorSound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B, ∀ s : Fin d → ℝ, (∀ j, 0 < s j) →
    (∀ y ∈ B, (∑ j, s j * y j) ≤ (∑ j, s j * x j)) →
    ∀ n : ℕ, 0 < n → ∀ F : V → Assignment (Fin n),
      (∑ j, s j * (rank (F (b j)) - x j / 3)) ≤ (∑ j, s j) * C * S.defect F

end Networks.Graph.QuestionTest
