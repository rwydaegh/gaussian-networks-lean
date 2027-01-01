import Networks.PackingEffectiveBase
import Networks.Digits

/-! Interface between the computable halting tests and the packing graph. -/
namespace Networks.Game

open Packing Expansion.Projection

/-- All tests use sixteen answers and a palette of thirty-two colors.
The degree and the loss per question are uniform in the program. -/
structure Family where
  count : ℕ → ℕ
  tests : ∀ e, Test (Fin (count e)) (fun _ => Fin 16) 32
  access : TestAccess tests
  positive : ∀ e, 0 < count e
  degree : ∀ e, (tests e).Degree 13
  gap : ℝ
  gap_pos : 0 < gap
  yes : ∀ e, Halts e → ∃ k : ℕ, 0 < k ∧
    ∃ F : Fin (count e) → Fin 16 → Assignment (Fin k), PVM F ∧ (tests e).loss F = 0
  no : ∀ e, ¬ Halts e → ∀ k : ℕ, 0 < k →
    ∀ F : Fin (count e) → Fin 16 → Assignment (Fin k), PVM F →
      gap * (count e : ℝ) ≤ (tests e).loss F

end Networks.Game
