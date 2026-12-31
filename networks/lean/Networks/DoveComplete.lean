import Networks.DoveWords
import Networks.DoveLift
import Networks.DoveOrthogonal
import Networks.DoveDouble
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Exact word representations satisfy every row of the three-corner lift. -/

namespace Networks.Dove

open Matrix
open scoped Matrix

noncomputable section

variable {V J : Type} {n : ℕ}

namespace Affine

/-- Aggregate repetitions in the list expansion without changing the linear combination. -/
def coefficients : Affine V → Word V →₀ ℝ
  | [] => 0
  | (q, w) :: row => Finsupp.single w (q : ℝ) + coefficients row

theorem linearCombination_eq_sum {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (Y : Word V → A) (row : Affine V) :
    Finsupp.linearCombination ℝ Y row.coefficients =
      (row.map fun t => (t.1 : ℝ) • Y t.2).sum := by
  induction row with
  | nil => simp [coefficients]
  | cons t row ih =>
    rcases t with ⟨q, w⟩
    simp [coefficients, ih]

theorem linearCombination_eq_eval (Y : Word V → Mat n) (row : Affine V) :
    Finsupp.linearCombination ℝ Y row.coefficients = row.eval Y := by
  induction row with
  | nil => simp [coefficients, eval]
  | cons t row ih =>
    rcases t with ⟨q, w⟩
    simp [coefficients, eval, ih]

end Affine

private theorem letter_orthogonal (U : V → Bool → Mat n)
    (hU : ∀ i b, IsOrthogonal (U i b)) (g : Letter V) :
    IsOrthogonal (Letter.eval U g) := by
  obtain ⟨i, b, d⟩ := g
  cases d
  · exact hU i b
  · exact (hU i b).transpose

private theorem word_orthogonal (U : V → Bool → Mat n)
    (hU : ∀ i b, IsOrthogonal (U i b)) (w : Word V) :
    IsOrthogonal (Word.eval U w) := by
  induction w with
  | nil => simp [IsOrthogonal]
  | cons g w ih =>
    exact (letter_orthogonal U hU g).mul ih

namespace System

variable (S : System V J) [Fintype V] [Fintype J] [DecidableEq V]

/-- A three-corner lift together with the exact rows needed for the finite system. -/
structure CompleteLift (U : V → Bool → Mat n) where
  lift : ThreeCornerLift (Word.eval U) [] [Letter.pos S.reward false] (decode S.kind U S.reward)
  triangle_row : ∀ t ∈ S.triples,
    1 + lift.T 0 1 t.1 + lift.T 1 2 t.2.1 + lift.T 0 2 t.2.2 =
      (3 : ℝ) • lift.triangle t.1 t.2.1 t.2.2
  residual_row : ∀ j,
    (((S.residual j).expand S.kind).map fun t => (t.1 : ℝ) • lift.T 0 1 t.2).sum = 0

/-- Exact orthogonal generators and zero decoded residuals give a complete three-corner lift. -/
def complete (U : V → Bool → Mat n)
    (hU : ∀ i b, (U i b)ᵀ * U i b = 1)
    (hsq : ∀ i, S.kind i = .proj → U i false * U i false = 1)
    (hzero : ∀ j, (S.residual j).eval (decode S.kind U) = 0) : S.CompleteLift U := by
  have hdecode : decode S.kind U S.reward = (1 / 2 : ℝ) • (1 + U S.reward false) := by
    simp [decode, S.reward_proj]
  have hR : Capacity.Edge.IsProjection (decode S.kind U S.reward) := by
    rw [hdecode]
    exact projection_of_orthogonal_involution (hU S.reward false) (hsq S.reward S.reward_proj)
  have hsign : Word.eval U [Letter.pos S.reward false] =
      (2 : ℝ) • decode S.kind U S.reward - 1 := by
    rw [Word.eval_singleton, Letter.eval_pos, hdecode]
    module
  have hwords (w : Word V) : (Word.eval U w)ᵀ * Word.eval U w = 1 ∧
      Word.eval U w * (Word.eval U w)ᵀ = 1 := by
    have h := word_orthogonal U hU w
    exact ⟨h, by simpa only [IsOrthogonal, transpose_transpose] using h.transpose⟩
  let L := threeCornerLift (Word.eval U) hwords [] [Letter.pos S.reward false] (Word.eval_nil U)
    (decode S.kind U S.reward) hR hsign
  refine ⟨L, fun t ht => L.triangle_row _ _ _ (S.eval_triple U hU hsq ht), fun j => ?_⟩
  let row := (S.residual j).expand S.kind
  change (row.map fun t => (t.1 : ℝ) • L.T 0 1 t.2).sum = 0
  rw [← Affine.linearCombination_eq_sum, Finsupp.linearCombination_apply]
  apply L.linear_row row.coefficients.support row.coefficients
  change Finsupp.linearCombination ℝ (Word.eval U) row.coefficients = 0
  rw [Affine.linearCombination_eq_eval, show row.eval (Word.eval U) =
    (S.residual j).eval (decode S.kind U) from Expr.eval_expand S.kind U _, hzero j]

theorem CompleteLift.reward_trace {U : V → Bool → Mat n} (L : S.CompleteLift U) :
    Capacity.Edge.tau L.lift.B = Capacity.Edge.tau (decode S.kind U S.reward) / 3 :=
  L.lift.B_trace

/-- An exact program gives all three-corner constraints on three copies of
the doubled coordinate space, with the original normalized reward divided by three. -/
theorem exists_complete_lift (hn : 0 < n) (X : V → Mat n)
    (hX : S.Valid X) (hzero : ∀ j, (S.residual j).eval X = 0) :
    ∃ (U : V → Bool → Mat (n + n)) (L : S.CompleteLift U),
      Capacity.Edge.tau L.lift.B = Capacity.Edge.tau (X S.reward) / 3 := by
  obtain ⟨U, hU, hsq, hdecoded, htrace⟩ := S.exists_exact_orthogonal_lift hn X hX hzero
  let L := S.complete U hU hsq hdecoded
  exact ⟨U, L, L.lift.B_trace.trans (congrArg (fun x : ℝ => x / 3) htrace)⟩

#print axioms complete
#print axioms exists_complete_lift

end System
end
end Networks.Dove
