import Networks.HeatReserve
import Networks.HeatReplaceClosure
import Networks.HeatReplaceResidualAssembly

/-! The finite-law entropy comparison for the physical Gaussian channel.
The degree bound fixes the gain window before any graph, dimension, or
power allocation is chosen. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin

theorem replacement : ReplacementEstimates := by
  apply HeatReplace.replacement_of_residual
  intro V _ _ n Δ ε T l X i C P _ α β u hu
  exact P.residualBound α β u hu.1 (X.replacementNoise_posDef i hu.1)

/-- The directed overlap coefficient in the doubled reward. -/
theorem comparison_with_reserve (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ l : Links, DraftLinkWindow l → physicalXi l ≤ ε ^ 2 → physicalT l ≤ ε ^ 4 →
      ∀ T : ℝ, 0 < T → T ≤ 1 / 100 →
      ∃ K : ℝ, 0 ≤ K ∧ Window Δ l T (physicalT l * physicalXi l * T ^ 2 / 2048) K :=
  reserve_of_replacement replacement Δ hΔ

/-- Uniform finite-law comparison under unconditional expected powers. -/
theorem comparison : Comparison := comparison_of_replacement replacement

end Networks.Heat
