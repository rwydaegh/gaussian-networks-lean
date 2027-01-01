import Networks.DoveSyntax
import Mathlib.Analysis.Convex.Hull

/-! The vector version of the polynomial rank interface, in ambient trace units. -/
noncomputable section
namespace Networks.MatrixBody

open Networks.Dove
open scoped Matrix Matrix.Norms.Frobenius
structure System (d : ℕ) (V J : Type) where
  kind : V → Kind
  residual : J → Expr V
  reward : Fin d → V
  reward_proj : ∀ j, kind (reward j) = .proj

namespace System
variable {d n : ℕ} {V J : Type} (S : System d V J)

def Valid (X : V → Mat n) : Prop := ∀ i, (S.kind i).Valid (X i)
def defect [Fintype J] (X : V → Mat n) : ℝ := ∑ j, ‖(S.residual j).eval X‖ ^ 2

def Stable [Fintype J] (K : Set (Fin d → ℝ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ X : V → Mat n, S.Valid X →
    ∀ (s : Fin d → ℝ) (H : ℝ), (∀ x ∈ K, ∑ j, s j * x j ≤ H) →
      ∑ j, s j * (X (S.reward j)).trace ≤ n * H + C * (∑ j, |s j|) * S.defect X

def Approaches [Fintype J] (x : Fin d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (_hn : 0 < n) (X : V → Mat n), S.Valid X ∧
    S.defect X ≤ ε * n ∧ ∀ j, |(X (S.reward j)).trace / n - x j| ≤ ε

def Realizes [Fintype J] (K : Set (Fin d → ℝ)) : Prop :=
  S.Stable K ∧ ∀ x ∈ K, S.Approaches x

end System
end Networks.MatrixBody
