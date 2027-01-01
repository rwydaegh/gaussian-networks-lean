import Networks.Classifications
import Networks.AbstractUpper
import Networks.AbstractFormula
import Networks.HeatAssembly

/-! The approximation theorem needs no infinite clock construction. -/
namespace Networks.Manuscript

open GapSelected GapAugEncode GapCore

def Lower : Prop :=
  ∃ b : ℚ, 0 < b ∧ FormulaLower b ∧ PaletteObstruction b ∧
    (∀ lower : ℕ, ¬ GapOracle.HasApproximation (fun d => lower ≤ nodeCount d)
      capacityNats cutSetNats (fun d => (b:ℝ) * (nodeCount d:ℝ))) ∧
    ∀ power : PowerConstraint,
      OrdinaryObstructionFor power b ∧ ObstructionFor power b ∧ PromisedObstructionFor power b ∧
        ExpressionObstructionFor power b

def ApproximationTheorem : Prop := Upper ∧ Lower

theorem approximation_of_heat (heat : Heat.Comparison) : ApproximationTheorem := by
  obtain ⟨G⟩ := Game.effective
  obtain ⟨F⟩ := hardFamily_of_game G
  have hL : 1 < (33 : ℕ) := by decide
  obtain ⟨a⟩ := PriceGap.exists_data heat hL ((13+1)*(32+2)*(32+1))
  obtain ⟨g⟩ := exists_gates a F.defect_pos
  obtain ⟨b,hb,hbγ⟩ := exists_absolute_coefficient F a
  have hcut := cut_agreement F a g (by decide)
  have ho := obstruction_at F a g hL hcut hb hbγ
  refine ⟨upper,b,hb,formula_lower F a g hL hcut hb hbγ,
    palette_at F a g hL hcut hb hbγ,ho.linear,fun power => ?_⟩
  have ob := obstructions_at F a g power hL hcut hb hbγ
  exact ⟨ob.2,ob.1,promise_obstructions F a g power hL hcut hb hbγ⟩

/-- A modular reduction of the three conclusions to local estimates and the matrix instance. -/
theorem results_of_local (h : Heat.LocalEstimates) (m : MatrixInstance) :
    RangeTheorem ∧ ScalarRange ∧ ApproximationTheorem := by
  have heat := Heat.comparison_of_local h
  obtain ⟨hr,hs⟩ := classifications heat m
  exact ⟨hr,hs,approximation_of_heat heat⟩

end Networks.Manuscript

#print axioms Networks.Manuscript.approximation_of_heat
#print axioms Networks.Manuscript.results_of_local

