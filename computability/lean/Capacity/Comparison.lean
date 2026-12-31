import Capacity.Halting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The rational comparison in the proof of the main theorem. -/

namespace Capacity

open Nat.Partrec (Code)

/-- A single rational approximation to the logarithm suffices for every machine.
Only the offset and the instance depend on the input code. -/
theorem comparison_gap {I : Type*} [Primcodable I] {V : I → ℝ} {allowed : I → Prop}
    {x : Code → I} {a : Code → QCode} {β Δ : ℚ} {E : ℝ}
    (hx : Computable x) (hallowed : ∀ c, allowed (x c)) (ha : Computable a)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hE : E ≤ (β : ℝ) * Δ / 8)
    (high : ∀ c : Code, (c.eval 0).Dom →
      Real.log 2 / 2 + (β : ℝ) * (a c).val - E ≤ V (x c))
    (low : ∀ c : Code, ¬ (c.eval 0).Dom →
      V (x c) ≤ Real.log 2 / 2 + (β : ℝ) * ((a c).val - (Δ : ℝ)) + E) :
    ∃ r, HaltingGap V allowed x r (β * Δ / 8) := by
  have hp : (0 : ℝ) < (β : ℝ) * Δ / 8 := by positivity
  obtain ⟨u, hu₁, hu₂⟩ := exists_rat_btwn
    (show Real.log 2 / 2 - (β : ℝ) * Δ / 8 < Real.log 2 / 2 + (β : ℝ) * Δ / 8 by
      linarith only [hp])
  obtain ⟨U, hU⟩ := QCode.surjective_val u
  obtain ⟨B, hB⟩ := QCode.surjective_val β
  obtain ⟨D, hD⟩ := QCode.surjective_val (-Δ / 2)
  let r (c : Code) := QCode.add U (QCode.mul B (QCode.add (a c) D))
  have hr : Computable r := QCode.add_comp.comp (Computable.const U)
    (QCode.mul_comp.comp (Computable.const B) (QCode.add_comp.comp ha (Computable.const D)))
  have hrval (c : Code) : (r c).val = u + β * ((a c).val + -Δ / 2) := by
    simp [r, hU, hB, hD]
  refine ⟨r, hx, hallowed, hr, by positivity, ?_, ?_⟩
  · intro c hc
    rw [hrval]
    push_cast
    linarith only [high c hc, hu₂, hE]
  · intro c hc
    rw [hrval]
    push_cast
    linarith only [low c hc, hu₁, hE]

end Capacity
