import Networks.GapFamily
import Networks.GapCutAgreement
import Networks.GapPromise
import Networks.GameEffective
import Networks.PriceGap

/-! Operational lower bound in the approximation theorem. -/

noncomputable section

namespace Networks.GapSelected

open GapCore

/-- The effective packed game family and the Gaussian finite-law comparison
supply one absolute rational coefficient. Both conclusions allow an oracle
for the actual cut-set quantity. -/
theorem approximation_both_powers_of_game (hHeat : Heat.Comparison) (G : Game.Family) :
    ∃ b : ℚ, 0 < b ∧ ∀ power : PowerConstraint,
      OrdinaryObstructionFor power b ∧ ObstructionFor power b ∧
        PromisedObstructionFor power b ∧ ExpressionObstructionFor power b := by
  obtain ⟨F⟩ := hardFamily_of_game G
  have hL : 1 < (33 : ℕ) := by decide
  obtain ⟨a⟩ := PriceGap.exists_data hHeat hL ((13+1)*(32+2)*(32+1))
  obtain ⟨g⟩ := exists_gates a F.defect_pos
  obtain ⟨b,hb,hbγ⟩ := exists_absolute_coefficient F a
  have hcut := cut_agreement F a g (by decide)
  refine ⟨b,hb,fun power => ?_⟩
  have ob := obstructions_at F a g power hL hcut hb hbγ
  exact ⟨ob.2,ob.1,promise_obstructions F a g power hL hcut hb hbγ⟩

/-- The computable gain-ceiling lower theorem, given the analytic comparison. -/
theorem approximation_both_powers_of_heat (hHeat : Heat.Comparison) :
    ∃ b : ℚ, 0 < b ∧ ∀ power : PowerConstraint,
      OrdinaryObstructionFor power b ∧ ObstructionFor power b ∧
        PromisedObstructionFor power b ∧ ExpressionObstructionFor power b := by
  obtain ⟨G⟩ := Game.effective
  exact approximation_both_powers_of_game hHeat G

theorem approximation_and_promise_of_heat (hHeat : Heat.Comparison) :
    ∃ b : ℚ, 0 < b ∧ Obstruction b ∧ PromisedObstruction b := by
  obtain ⟨b,hb,h⟩ := approximation_both_powers_of_heat hHeat
  exact ⟨b,hb,(h .expected).2.1,(h .expected).2.2.1⟩

end Networks.GapSelected

#print axioms Networks.GapSelected.approximation_both_powers_of_heat
