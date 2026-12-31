import Capacity.ChannelCode
import Capacity.Physical
import Capacity.Gaussian
import Capacity.Operational
import Capacity.Comparison
import Capacity.Length

/-! The two rate bounds, with the matrix and entropy estimates as hypotheses.
Rates here are divided by the number of real coordinates. -/
noncomputable section
namespace Capacity
open Matrix
open Nat.Partrec (Code)
open Letters.Operational (User)

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def Projection {n : ℕ} (P : Sq n) : Prop := Pᵀ = P ∧ P * P = P

/-- K has blocks bᵢⱼ above the diagonal and −bᵢⱼᵀ below. -/
structure Data (l : ℕ) where
  m : ℕ
  positive : 0 < m
  A : Matrix (Fin (l*m)) (Fin (l*m)) ℚ
  B : Matrix (Fin (l*m)) (Fin (l*m)) ℚ
  K : Matrix (Fin (l*m)) (Fin (l*m)) ℚ
  R : Matrix (Fin (l*m)) (Fin (l*m)) ℚ
  zeroTrace : B.trace = 0
  b : ℚ

namespace Data
variable {l : ℕ} (g : Data l) (s ξ : ℚ)

abbrev H : Channel := Physical.channel s ξ g.A g.B g.R
def offset : ℚ := g.b - g.R.trace / g.m

/-- Lift a coefficient matrix independently at each time. -/
abbrev lift (k : ℕ) (M : Matrix (Fin (l*g.m)) (Fin (l*g.m)) ℚ) : Sq (l*g.m*k) :=
  (g.H 0 0).lift k M

def block (k : ℕ) (Q : Sq (l*g.m*k)) : Prop :=
  Projection Q ∧ g.lift k g.A * Q = Q * g.lift k g.A

/-- The unnormalized block score mk σ(Q). Both orientations of each edge
occur in the Frobenius norm. -/
def blocks (k : ℕ) (Q : Sq (l*g.m*k)) : ℝ :=
  (g.lift k g.R * Q).trace +
    Tangent.frobSq (Tangent.tangent Q (g.lift k g.K)ᵀ) / 2

def score (k : ℕ) (P : Sq (l*g.m*k)) : ℝ :=
  Physical.score s (g.lift k g.A) (g.lift k g.B) (g.lift k g.R) P

def coeff (k : ℕ) (P : Sq (l*g.m*k)) : ℝ :=
  let D := g.lift k (1 + ξ • g.A)
  let F := g.lift k (ξ ^ 2 • (s • g.B + s ^ 2 • g.R))
  (F * (P - 1)).trace - Tangent.frobSq (P * D * (1 - P))

/-- The input from the block construction, before the channel perturbation. -/
structure Game (c : Code) (Δ : ℚ) : Prop where
  yes : (c.eval 0).Dom → ∃ k : ℕ, 0 < k ∧ ∃ Q, g.block k Q ∧
    Q.trace = ((l*g.m:ℕ) : ℝ) * k / 2 ∧
    (g.m:ℝ) * k * (g.b:ℝ) ≤ g.blocks k Q
  no : ¬ (c.eval 0).Dom → ∀ k : ℕ, 0 < k → ∀ Q, g.block k Q →
    g.blocks k Q ≤ (g.m:ℝ) * k * ((g.b:ℝ) - Δ)

/-- Projection estimates, including the trace requirement for the lower bound. -/
structure Perturbation (C : ℝ) : Prop where
  upper : ∀ k : ℕ, 0 < k → ∀ P, Projection P → ∃ Q, g.block k Q ∧
    g.score s k P ≤ (s:ℝ)^2 * g.blocks k Q + C * ((l*g.m*k:ℕ):ℝ) * (s:ℝ)^3
  lower : ∀ k : ℕ, 0 < k → ∀ Q, g.block k Q → ∃ P, Projection P ∧
    P.trace = Q.trace ∧
    (s:ℝ)^2 * g.blocks k Q - C * ((l*g.m*k:ℕ):ℝ) * (s:ℝ)^3 ≤ g.score s k P

/-- The entropy estimate after adding back at most n/2 in the converse.
Its two errors have been enlarged to s^15 per coordinate for s ≤ 1. -/
structure Entropy (C : ℝ) : Prop where
  upper : ∀ k : ℕ, 0 < k → ∀ u v : User (l*g.m*k), u.energy (1/2) → v.energy (1/2) →
    ∃ P, Projection P ∧ (g.H s ξ).sumInfo k u v ≤
      ((l*g.m*k:ℕ):ℝ) * (Real.log 2 / 2 + C * (s:ℝ)^15) +
        (s:ℝ)^12 / 4 * g.coeff s ξ k P
  lower : ∀ k : ℕ, 0 < k → ∀ P, Projection P →
    ((l*g.m*k:ℕ):ℝ) * (Real.log 2 / 2 - C * (s:ℝ)^15) +
      (s:ℝ)^12 / 4 * g.coeff s ξ k P ≤
      ((l*g.m*k:ℕ):ℝ) * (g.H s ξ).gaussianRate k P ((1 : Sq (l*g.m*k))-P)

def alpha (l : ℕ) (s ξ : ℚ) : ℚ := ξ^2 * s^14 / (4 * (l:ℚ))
def err (s ξ : ℚ) (C : ℝ) : ℝ := ((ξ:ℝ)^2 / 4 * C + C) * (s:ℝ)^15

theorem identity (k : ℕ) (P : Sq (l*g.m*k)) (hp : Projection P) :
    g.coeff s ξ k P = (ξ:ℝ)^2 * (g.score s k P -
      (s:ℝ)^2 * g.m * k * ((g.R.trace:ℝ) / g.m)) :=
  Physical.bridge_lift (g.H 0 0) k g.m s ξ g.A g.B g.R P g.positive hp.2 g.zeroTrace

variable {g s ξ} {c : Code} {C : ℝ} {Δ : ℚ}

theorem upper (hl : 0 < l) (game : g.Game c Δ) (geom : g.Perturbation s C)
    (ent : g.Entropy s ξ C) (hc : ¬ (c.eval 0).Dom) :
    (g.H s ξ).capacity ≤ Real.log 2 / 2 +
      (alpha l s ξ : ℝ) * ((g.offset : ℝ) - Δ) + err s ξ C := by
  have hm := g.positive
  apply Channel.capacity_le _ (Nat.mul_pos hl hm)
  intro k hk u v hu hv
  obtain ⟨P,hP,h⟩ := ent.upper k hk u v hu hv
  obtain ⟨Q,hQ,h'⟩ := geom.upper k hk P hP
  have hh := h'.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (game.no hc k hk Q hQ) (sq_nonneg (s:ℝ))) _)
  rw [identity _ _ _ _ _ hP] at h
  refine h.trans ?_
  have step := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (s:ℝ)^12 / 4 * (ξ:ℝ)^2 by positivity)
  change _ ≤ ((l*g.m*k:ℕ):ℝ) * _
  unfold alpha offset err
  push_cast at step ⊢
  have hL : (l:ℝ) ≠ 0 := by positivity
  have hM : (g.m:ℝ) ≠ 0 := by positivity
  field_simp at step ⊢
  linarith only [step]

theorem lower (hl : 0 < l) (game : g.Game c Δ) (geom : g.Perturbation s C)
    (ent : g.Entropy s ξ C) (hc : (c.eval 0).Dom) :
    Real.log 2 / 2 + (alpha l s ξ : ℝ) * (g.offset : ℝ) - err s ξ C ≤
      (g.H s ξ).gaussian := by
  have hm := g.positive
  obtain ⟨k,hk,Q,hQ,htr,hq⟩ := game.yes hc
  obtain ⟨P,hP,ht,h'⟩ := geom.lower k hk Q hQ
  have hh := (sub_le_sub_right (mul_le_mul_of_nonneg_left hq (sq_nonneg (s:ℝ))) _).trans h'
  have h := ent.lower k hk P hP
  rw [identity _ _ _ _ _ hP] at h
  refine le_trans ?_ ((g.H s ξ).projectorRate_le_gaussian hk P hP.1 hP.2 (ht.trans htr))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((l*g.m*k:ℕ):ℝ) by positivity)
  refine le_trans ?_ h
  have step := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (s:ℝ)^12 / 4 * (ξ:ℝ)^2 by positivity)
  unfold alpha offset err
  push_cast at step ⊢
  have hL : (l:ℝ) ≠ 0 := by positivity
  have hM : (g.m:ℝ) ≠ 0 := by positivity
  field_simp at step ⊢
  linarith only [step]

end Data
end Capacity
