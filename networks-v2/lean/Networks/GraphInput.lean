import Networks.Expansion

/-!
A finite projection test for the fixed-value scalar core. Soundness
applies to arbitrary projections. Lower witnesses solve the partitions
and forbidden products exactly.
-/

noncomputable section

namespace Networks.Graph

open Capacity.Edge Expansion.Projection

structure QuestionTest (Q V : Type*) [Fintype Q] [Fintype V] where
  question : V → Q
  answer : V
  forbidden : Finset (V × V)
  loopless : ∀ i, (i, i) ∉ forbidden
  within : ∀ i j, question i = question j → i ≠ j →
    (i, j) ∈ forbidden ∨ (j, i) ∈ forbidden

namespace QuestionTest

variable {Q V : Type*} [Fintype Q] [Fintype V] (S : QuestionTest Q V)

def occurrences (q : Q) : Finset V := by
  classical
  exact Finset.univ.filter fun i => S.question i = q

@[simp] theorem mem_occurrences {q : Q} {i : V} :
    i ∈ S.occurrences q ↔ S.question i = q := by
  classical
  simp [occurrences]

def defect {n : ℕ} (F : V → Assignment (Fin n)) : ℝ :=
  (∑ q : Q, sqNorm ((∑ i ∈ S.occurrences q, (F i).val) - 1)) +
    ∑ e ∈ S.forbidden, overlap (F e.1) (F e.2)

theorem defect_nonneg {n : ℕ} (F : V → Assignment (Fin n)) :
    0 ≤ S.defect F :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ => overlap_nonneg _ _)

def Sound (u C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ F : V → Assignment (Fin n),
    rank (F S.answer) ≤ u + C * S.defect F

def ExactApproaches (u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ F : V → Assignment (Fin n),
    (∀ q, ∑ i ∈ S.occurrences q, (F i).val = 1) ∧
    (∀ e ∈ S.forbidden, overlap (F e.1) (F e.2) = 0) ∧
    |rank (F S.answer) - u| < ε

end QuestionTest

end Networks.Graph
