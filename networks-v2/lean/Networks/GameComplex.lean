import Networks.GameEffective
import Capacity.ComplexGames

/-! The loss bound for the same finite tables also holds for complex
projective measurements, with the same normalization and constant. -/

namespace Networks.Game

open Matrix Packing Expansion.Projection
open Capacity.ComplexGames (realify realify_conjTranspose tau_realify_mul)

noncomputable section

variable {n k : ℕ}

abbrev ComplexAnswer (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

def ComplexPVM (F : Fin n → Fin 16 → ComplexAnswer k) : Prop :=
  (∀ x a, (F x a).IsHermitian ∧ F x a * F x a = F x a) ∧
  (∀ x, (∑ a, F x a) = 1) ∧
  ∀ x a b, a ≠ b → F x a * F x b = 0

def complexLoss (T : Test (Fin n) (fun _ => Fin 16) 32)
    (F : Fin n → Fin 16 → ComplexAnswer k) : ℝ :=
  ∑ e ∈ T.H, ∑ a ∈ T.forbidden e.1 e.2, (F e.1 a.1 * F e.2 a.2).trace.re / k

/-- Each complex strategy has a real strategy of twice the dimension and identical loss. -/
theorem real_strategy (T : Test (Fin n) (fun _ => Fin 16) 32)
    (F : Fin n → Fin 16 → ComplexAnswer k) (hF : ComplexPVM F) :
    ∃ G : Fin n → Fin 16 → Assignment (Fin (k+k)), PVM G ∧ T.loss G = complexLoss T F := by
  let G (x : Fin n) (a : Fin 16) : Assignment (Fin (k+k)) :=
    ⟨realify k (F x a), by
      constructor
      · rw [← realify_conjTranspose, (hF.1 x a).1.eq]
      · rw [← map_mul, (hF.1 x a).2]⟩
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · intro x
    change (∑ a, realify k (F x a)) = 1
    rw [← map_sum, hF.2.1, map_one]
  · intro x a b h
    change realify k (F x a) * realify k (F x b) = 0
    rw [← map_mul, hF.2.2 x a b h, map_zero]
  · simp only [Test.loss, complexLoss, G, overlap, tau_realify_mul]

theorem Family.no_complex (S : Family) (e : ℕ) (he : ¬ Halts e) (hk : 0 < k)
    (F : Fin (S.count e) → Fin 16 → ComplexAnswer k) (hF : ComplexPVM F) :
    S.gap * S.count e ≤ complexLoss (S.tests e) F := by
  obtain ⟨G, hG, h⟩ := real_strategy (S.tests e) F hF
  exact (S.no e he (k+k) (Nat.add_pos_left hk k) G hG).trans_eq h

theorem effective_complex :
    ∃ S : Family, ∀ e, ¬ Halts e → ∀ k : ℕ, 0 < k →
      ∀ F : Fin (S.count e) → Fin 16 → ComplexAnswer k, ComplexPVM F →
        S.gap * S.count e ≤ complexLoss (S.tests e) F := by
  obtain ⟨S⟩ := effective
  exact ⟨S, fun e he _ hk => S.no_complex e he hk⟩

end
end Networks.Game

#print axioms Networks.Game.effective_complex
