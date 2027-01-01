import Networks.Results
import Networks.HeatComparison

/-! The optimal order of the uniform additive error, in bits per use. -/
namespace Networks.Manuscript
open GapSelected GapAugEncode GapCore GapScale Capacity

theorem approximation : ApproximationTheorem :=
  approximation_of_heat Heat.comparison

theorem optimal_error :
    (∃ estimate : Network → QCode, Computable estimate ∧
      ∀ d : Network, ∀ G : ℕ, (decodeFull d).gainBound G →
        ErrorAt estimate d (scale (nodeCount d) G)) ∧
    ∃ b : ℚ, 0 < b ∧ ∀ power : PowerConstraint,
      ∀ G : ℕ → ℕ, Computable G → (∀ n, 1 ≤ G n) → ∀ lower : ℕ,
        ¬ ∃ estimate : Network →. QCode, Partrec estimate ∧
          ∀ d, Eligible G lower d → ∃ q ∈ estimate d,
            |(q.val : ℝ) - capacityNatsFor power d / Real.log 2| ≤
              (b : ℝ) * (scale (nodeCount d) (G (nodeCount d)) : ℝ) := by
  obtain ⟨⟨estimate,hc,h⟩,b,hb,_,_,_,hl⟩ := approximation
  exact ⟨⟨estimate,hc,fun d => (h d).2.2⟩, b,hb,fun power G hG hpos lower =>
    (hl power).1 ⟨G,hG,hpos,lower⟩⟩

theorem cut_set_obstructions :
    ∃ b : ℚ, 0 < b ∧ FormulaLower b ∧ PaletteObstruction b ∧
      (∀ lower : ℕ, ¬ GapOracle.HasApproximation (fun d => lower ≤ nodeCount d)
        capacityNats cutSetNats (fun d => (b:ℝ) * (nodeCount d:ℝ))) ∧
      ∀ power : PowerConstraint,
        OrdinaryObstructionFor power b ∧ ObstructionFor power b ∧ PromisedObstructionFor power b ∧
          ExpressionObstructionFor power b :=
  approximation.2

end Networks.Manuscript

#print axioms Networks.Manuscript.approximation
#print axioms Networks.Manuscript.optimal_error
#print axioms Networks.Manuscript.cut_set_obstructions
