import Networks.HeatFinalReduction

/-! The retained coefficient can be chosen explicitly. The loss is in
the doubled reward, while the entropy comparison is in ordinary nats. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin

theorem edgeReserve_eq (l : Links) (T : ℝ) :
    edgeReserve (11 / 5) l T = physicalT l * physicalXi l * T ^ 2 / 2048 := by
  norm_num [edgeReserve, draftLossCoeff, LupinLoss.commonLoss, heatLoss, min_def, max_def]
  ring

/-- The numerical edge reserve is independent of the degree. Only the
admissible gain window and the dependence price use the degree bound. -/
theorem reserve_of_replacement (h : ReplacementEstimates) (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ l : Links, DraftLinkWindow l → physicalXi l ≤ ε ^ 2 → physicalT l ≤ ε ^ 4 →
      ∀ T : ℝ, 0 < T → T ≤ 1 / 100 →
      ∃ K : ℝ, 0 ≤ K ∧ Window Δ l T (physicalT l * physicalXi l * T ^ 2 / 2048) K := by
  obtain ⟨K, _, hrep⟩ := h Δ hΔ
  let c := 41760 * ((Δ : ℝ) + 2)
  let C := localBudget (Split.faintCost Δ 6944) c K
  have hw : 0 ≤ Split.faintCost Δ 6944 := (Split.faintCost_pos Δ (by norm_num)).le
  have hc : 0 ≤ c := by unfold c; positivity
  have hC : 0 ≤ C := localBudget_nonneg c K hw
  obtain ⟨ε,he,_,he',hsmall⟩ := exists_tolerance Δ (A := 11 / 5)
    (M := 20 + 20 * (Δ : ℝ)) zero_lt_one hC (by positivity)
  refine ⟨ε, he, ?_⟩
  intro l hl hξ ht T hT hT'
  have reg : Regime Δ ε l T := ⟨hΔ,he,he',hl,hξ,ht,hT,hT'⟩
  have hK : 0 ≤ classCost Δ C ε l T := classCost_nonneg hC
  rw [← edgeReserve_eq]
  refine ⟨_, averageCost_nonneg Δ (sigma ε l T) hK,
    window_of_class l T _ reg.sigma_pos hK ?_⟩
  intro V _ _ E hE p x hx hx' hprice
  apply classPriceWindow_of_local reg E hE p x hx hx' hprice hC hsmall
  intro n X
  exact X.local_of_flow hw X.faint X.cross_bound (X.flow_of_cross hc X.cross_bound) (hrep X)

end Networks.Heat
