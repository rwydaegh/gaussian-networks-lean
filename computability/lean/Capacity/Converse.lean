import Capacity.Reduction
import Capacity.TraceRound

/-! The remaining analytic statement for the converse is about two finite
mixtures in a Euclidean space of arbitrary dimension. It mentions neither
games, Turing machines nor the capacity of a channel. -/
noncomputable section
namespace Capacity
open Matrix
open Letters.Operational (User)
open scoped Matrix.Norms.L2Operator

def observationSum {n : ℕ} (u v : User n) (D F : Sq n) (s : ℝ) :=
  (Channel.through 1 u).messageInfo (Channel.through (s^6 • D) v) 1 +
  (Channel.through (1 - (s^12 / 2) • F) v).messageInfo
    (Channel.through ((1 - 3*s^12/4) • (1 : Sq n)) u) 1

/-- Only the estimate before threshold rounding, for finite input laws
with the two actual per-codeword bounds, is used. -/
def FiniteConverse (C δ : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < δ → ∀ n : ℕ, 0 < n → ∀ D F : Sq n,
    (D-1).PosSemidef → ‖D‖ ≤ 101/100 → Fᵀ = F → ‖F‖ ≤ 1 →
    ∀ u v : User n, u.energy (1/2) → v.energy (1/2) →
    ∃ X : Sq n, X.PosSemidef ∧ (1-X).PosSemidef ∧
      observationSum u v D F s ≤
        n * (Real.log 2 / 2 + C * s^16) + s^12 / 2 * matrixCovarianceCoefficient X D F

theorem finite_upper {C δ : ℝ} (analytic : FiniteConverse C δ)
    {l : ℕ} (hl : 0 < l) (g : Data l) (s ξ : ℚ)
    (hs : 0 < s) (hδ : (s:ℝ) < δ) (hs1 : (s:ℝ) ≤ 1)
    (hD : ∀ k : ℕ, let D := g.lift k (1 + ξ • g.A)
                   (D-1).PosSemidef ∧ ‖D‖ ≤ 101 / 100)
    (hF : ∀ k : ℕ, let F := g.lift k (ξ ^ 2 • (s • g.B + s ^ 2 • g.R))
                   Fᵀ = F ∧ ‖F‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hCM : C ≤ M) :
    ∀ k : ℕ, 0 < k → ∀ u v : User (l*g.m*k), u.energy (1/2) → v.energy (1/2) →
      ∃ P, Projection P ∧ (g.H s ξ).sumInfo k u v ≤
        ((l*g.m*k:ℕ):ℝ) * (Real.log 2 / 2 + M * (s:ℝ)^15) +
          (s:ℝ)^12 / 4 * g.coeff s ξ k P := by
  intro k hk u v h₁ h₂
  let D := g.lift k (1 + ξ • g.A)
  let F := g.lift k (ξ ^ 2 • (s • g.B + s ^ 2 • g.R))
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hn := Nat.mul_pos (Nat.mul_pos hl g.positive) hk
  obtain ⟨X, hX, hX₁, h⟩ := analytic s hs' hδ _ hn D F (hD k).1 (hD k).2
    (hF k).1 (hF k).2 u v h₁ h₂
  obtain ⟨P, hP, hp, hround⟩ := exists_trace_round X D F hX hX₁ (hD k).1
  refine ⟨P, ⟨hP,hp⟩, ?_⟩
  have he : (g.H s ξ).sumInfo k u v = observationSum u v D F s := by
    have hh := Physical.links s ξ g.A g.B g.R k
    have hD' : D = 1 + (ξ:ℝ) • g.lift k g.A := by
      unfold D Data.lift
      rw [Channel.lift_add, Channel.lift_one, Channel.lift_smul]
    have hF' : F = (ξ:ℝ)^2 • ((s:ℝ) • g.lift k g.B + (s:ℝ)^2 • g.lift k g.R) := by
      unfold F Data.lift
      rw [Channel.lift_smul, Channel.lift_add, Channel.lift_smul, Channel.lift_smul,
        Rat.cast_pow, Rat.cast_pow]
    unfold Channel.sumInfo observationSum Data.H
    rw [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, hD', hF']
    rfl
  rw [he]
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)) ?_)
  · exact (mul_le_mul_of_nonneg_right hCM (by positivity : 0 ≤ (s:ℝ)^16)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs'.le hs1 (by decide : 15 ≤ 16)) hM)
  · change 2 * _ ≤ g.coeff s ξ k P at hround
    linarith only [mul_le_mul_of_nonneg_left hround (by positivity : 0 ≤ (s:ℝ)^12)]

end Capacity
