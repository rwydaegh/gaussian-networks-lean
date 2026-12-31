import Capacity.Edges
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef

/-! Finite real matrix programs at the input of the three-corner reduction.
The price uses the ordinary trace and the unnormalized Frobenius norm. -/

namespace Networks.Dove

open Matrix
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

inductive Kind where
  | proj
  | contr
  | symm
deriving DecidableEq

def Kind.Valid (k : Kind) {n : ℕ} (X : Mat n) : Prop :=
  match k with
  | .proj => Capacity.Edge.IsProjection X
  | .contr => (1 - Xᵀ * X).PosSemidef
  | .symm => Xᵀ = X ∧ (1 - Xᵀ * X).PosSemidef

inductive Expr (V : Type) where
  | var (i : V)
  | const (q : ℚ)
  | add (p q : Expr V)
  | mul (p q : Expr V)
  | adj (p : Expr V)

variable {V J : Type} {n : ℕ}

def Expr.eval (X : V → Mat n) : Expr V → Mat n
  | .var i => X i
  | .const q => (q : ℝ) • (1 : Mat n)
  | .add p q => p.eval X + q.eval X
  | .mul p q => p.eval X * q.eval X
  | .adj p => (p.eval X)ᵀ

structure System (V J : Type) where
  kind : V → Kind
  residual : J → Expr V
  reward : V
  reward_proj : kind reward = .proj

namespace System

variable (S : System V J)

def Valid (X : V → Mat n) : Prop := ∀ i, (S.kind i).Valid (X i)

theorem reward_projection {X : V → Mat n} (h : S.Valid X) :
    Capacity.Edge.IsProjection (X S.reward) := by
  have hp := h S.reward
  rw [S.reward_proj] at hp
  exact hp

def defect [Fintype J] (X : V → Mat n) : ℝ := ∑ j, ‖(S.residual j).eval X‖ ^ 2

def Stable [Fintype J] (v : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ X : V → Mat n, S.Valid X →
    (X S.reward).trace ≤ v * n + C * S.defect X

def Approaches (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (_hn : 0 < n) (X : V → Mat n),
    S.Valid X ∧ (∀ j, (S.residual j).eval X = 0) ∧
      |Capacity.Edge.tau (X S.reward) - v| < ε

theorem defect_nonneg [Fintype J] (X : V → Mat n) : 0 ≤ S.defect X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem defect_eq_zero_iff [Fintype J] (X : V → Mat n) :
    S.defect X = 0 ↔ ∀ j, (S.residual j).eval X = 0 := by
  rw [defect, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

end System
end
end Networks.Dove
