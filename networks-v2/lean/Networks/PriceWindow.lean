import Networks.HeatInterface
import Networks.PriceBase

/-! Dyadic calibration of a common heat comparison and the uniform
small-rate bound used in the relay transfer. -/

noncomputable section

namespace Networks.Price

open Lupin CoreScore

theorem exists_window_lt (h : Heat.Comparison) (Δ : ℕ) (hΔ : 1 ≤ Δ) {T δ : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1 / 100) (hδ : 0 < δ) :
    ∃ (l : Links) (κ K : ℝ), DraftLinkWindow l ∧ physicalT l < δ ∧ physicalXi l ≤ 1 ∧
      Exact.PosDyadic l.noise ∧ Exact.PosDyadic l.weak ∧ Exact.PosDyadic l.edge ∧
      0 < κ ∧ 0 ≤ K ∧ Heat.Window Δ l T κ K := by
  obtain ⟨ε,hε,hcmp⟩ := h Δ hΔ
  obtain ⟨l,hl,hξ,ht,hr,hw,he⟩ := exists_dyadic_draft_links
    (ξmax := min (ε ^ 2) 1) (tmax := fun _ => min (ε ^ 4) δ)
    (lt_min (pow_pos hε _) zero_lt_one) (fun _ _ _ => lt_min (pow_pos hε _) hδ)
  obtain ⟨κ,K,hκ,hK,hwin⟩ := hcmp l hl (hξ.le.trans (min_le_left _ _))
    (ht.le.trans (min_le_left _ _)) T hT hT1
  exact ⟨l,κ,K,hl,ht.trans_le (min_le_right _ _),hξ.le.trans (min_le_right _ _),
    hr,hw,he,hκ,hK,hwin⟩

private theorem component_bounds {l : Links} (hl : DraftLinkWindow l) {x u T : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hT : 0 < T) (hu : |u - T| ≤ physicalT l ^ 2 * T) :
    0 < x * Real.log (1 + u) / 2 ∧ x * Real.log (1 + u) / 2 < 3 * T / 4 := by
  have ht : physicalT l ^ 2 < 1 / 2 := by
    nlinarith only [hl.t_pos,hl.t_small]
  have hsmall := hu.trans_lt (mul_lt_mul_of_pos_right ht hT)
  have hu0 : 0 < u := by linarith only [(abs_lt.mp hsmall).1,hT]
  have hlog := Real.log_pos (show 1 < 1 + u by linarith only [hu0])
  refine ⟨by positivity, ?_⟩
  have hlog' := Real.log_le_sub_one_of_pos (show 0 < 1 + u by positivity)
  linarith only [mul_lt_mul_of_pos_right hx1 hlog,hlog',(abs_lt.mp hsmall).2]

theorem rate_bounds (l : Links) (hl : DraftLinkWindow l) (p : DraftPower) {x T : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hw : DraftPriceWindow l p x T) (b : Bool) :
    0 < rate l p x b ∧ rate l p x b < 3 * T / 4 := by
  cases b
  · exact component_bounds hl hx hx1 hw.snr_pos hw.activeA
  · exact component_bounds hl (sub_pos.mpr hx1) (sub_lt_self _ hx) hw.snr_pos hw.activeB

end Networks.Price
