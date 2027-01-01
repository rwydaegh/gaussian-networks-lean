import Networks.HeatFaint
import Networks.HeatCrossLocal
import Networks.HeatFlowComplete
import Networks.HeatReplacePairLaws

/-! All local estimates besides the pointwise replacement have now
been specialized to the centered finite experiment. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin

/-- A uniform replacement bound at each fixed degree. -/
def ReplacementEstimates : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ → ∃ K : ℝ, 0 ≤ K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} {ε : ℝ} {l : Links} {T : ℝ},
      ∀ X : Experiment V n Δ ε l T, X.Replacement K

theorem localEstimates_of_replacement (h : ReplacementEstimates) : LocalEstimates := by
  intro Δ hΔ
  obtain ⟨K, _, hrep⟩ := h Δ hΔ
  have hw : 0 ≤ Split.faintCost Δ 6944 := (Split.faintCost_pos Δ (by norm_num)).le
  let c := 41760 * ((Δ : ℝ) + 2)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨1, localBudget (Split.faintCost Δ 6944) c K, 11 / 5,
    zero_lt_one, localBudget_nonneg _ _ hw, ?_⟩
  intro V _ _ n ε l T _ X
  exact X.local_of_flow hw X.faint X.cross_bound (X.flow_of_cross hc X.cross_bound) (hrep X)

theorem comparison_of_replacement (h : ReplacementEstimates) : Comparison :=
  comparison_of_local (localEstimates_of_replacement h)

end Networks.Heat
