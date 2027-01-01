import Networks.HeatClip
import Networks.HeatClipBudget
import Networks.HeatConstants

/-! Combine the clipping bounds with the local heat estimates. -/

noncomputable section

namespace Networks.Heat

open Matrix Lupin CoreScore
open scoped BigOperators MatrixOrder

variable {V d : Type} [Fintype V] [DecidableEq V] [Fintype d] [DecidableEq d]

/-- The conditioned Gaussian score comparison with the two clipping
hypotheses discharged by the original covariance matrices. -/
theorem compare_with_covariance_clipping {Δ : ℕ} {ε T : ℝ} {l : Links}
    {E : Finset (V × V)} (hE : Bounded Δ E) (reg : Regime Δ ε l T)
    {c z : V → ℝ} {X : V → LupinHeat.Vertex} {B F D : V → ℝ}
    {C S H : V → Matrix d d ℝ} {C₀ A TC : ℝ}
    (hc : ∀ i, |c i / physicalR l - T| ≤ physicalT l ^ 2 * T)
    (hz : ∀ i, |z i - T| ≤ physicalT l ^ 2 * T)
    (hC : ∀ i, (C i).PosSemidef) (hS : ∀ i, (S i).PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (hlo : ∀ i, (H i - contraction Δ ε l T •
      (S i + incomingCovariance (incoming E) (physicalXi l) C i)).PosSemidef)
    (hhi : ∀ i, ((2 - contraction Δ ε l T) •
      (S i + incomingCovariance (incoming E) (physicalXi l) C i) - H i).PosSemidef)
    (hw : ∀ i, (X i).w = spectralExcess (1 / 10) ((hC i).add (hS i)))
    (hg : ∀ i, (X i).gaussian = gaussianScore (physicalR l)
      (1 / (physicalR l + c i)) (1 / (1 + z i)) (C i) (S i)
      (physicalT l • Heat.spectralCap (3 / 20) (hH i)))
    (hB : ∀ i, B i = ∑ j ∈ neighborhood E i, ((X j).d + physicalT l * (X j).e + (X j).w))
    (hF : ∀ i, F i = B i + physicalT l * T *
      (((1 - thresholdAt T (hC i)) * C i).trace + (thresholdAt T (hC i) * H i).trace))
    (hC₀ : 0 ≤ C₀) (he₀ : ∀ i, 0 ≤ (X i).e)
    (hsmall : LupinHeat.localCost (1 / 100) C₀ * ε * (20 + 20 * (Δ : ℝ)) ≤
      draftLossCoeff (heatLoss A) (1 / 32) / 2)
    (htc : ∑ i, D i ≤ ((Δ : ℝ) + 1) * TC)
    (hloc : ∀ i, LupinHeat.Local (X i) (1 / 100) (physicalT l) ε (physicalXi l)
      (sigma ε l T) C₀ A (B i) (F i) (D i)) :
    let P (i : V) := thresholdAt T (clipCov_posSemidef (1 / 10) ((hC i).add (hS i)) (hC i))
    (∑ i, (X i).score) ≤ draftEndpoint (physicalR l) c z P -
      edgeReserve A l T * edgeTrace (incoming E) P + classCost Δ C₀ ε l T * TC := by
  let C' (i : V) := clipCov (1 / 10) ((hC i).add (hS i)) (C i)
  let S' (i : V) := clipCov (1 / 10) ((hC i).add (hS i)) (S i)
  let hC' (i : V) : (C' i).PosSemidef := clipCov_posSemidef _ _ (hC i)
  let hS' (i : V) : (S' i).PosSemidef := clipCov_posSemidef _ _ (hS i)
  let t := physicalT l
  let ξ := physicalXi l
  let κ := contraction Δ ε l T
  have ht : 0 < t := reg.links.t_pos
  have hξ : 0 ≤ ξ := reg.links.xi_pos.le
  have ht₁ : t ≤ 1 / 1000000 := reg.t_small
  have hκ : 99 / 100 ≤ κ := reg.contraction_lo
  have hcap : ∀ i, ((1 / 10 : ℝ) • 1 - (C' i + S' i)).PosSemidef :=
    covariance_clipping_cap hC hS
  have hnoise : ∀ i, ((t * (3 / 20)) • 1 -
      (κ * t) • (S' i + incomingCovariance (incoming E) ξ C' i)).PosSemidef :=
    covariance_clipping_noise_cap hE hξ reg.degree_xi (by linarith only [hκ]) reg.contraction_hi ht.le hC hS
  have hclip : (∑ i, (X i).gaussian) ≤
      draftClippedScore (incoming E) (physicalR l) t ξ κ c z C' S' - (1 / 32) * ∑ i, (X i).w := by
    simp only [hw, hg]
    exact covariance_clipping_gain hE ht.le ht₁ hξ reg.degree_xi hκ reg.contraction_hi
      reg.links.gamma_lo reg.links.gamma_hi reg.links.r_eq reg.contact.le reg.contact_le
      hc hz hC hS hH hlo hhi
  have hde (i : V) : 0 ≤ (X i).d + t * (X i).e := add_nonneg (hloc i).d0 (mul_nonneg ht.le (he₀ i))
  have hB₀ : (∑ i, B i) ≤ (1 + (Δ : ℝ)) *
      ((∑ i, ((X i).d + t * (X i).e)) + ∑ i, spectralExcess (1 / 10) ((hC i).add (hS i))) := by
    have hb (j : V) : 0 ≤ (X j).d + t * (X j).e + (X j).w := add_nonneg (hde j) (hloc j).w0
    have h := draft_baseline_budget (incoming E) (outdegree_filter hE) hb
    have hsum : (∑ i, (((X i).d + t * (X i).e) + (X i).w)) =
        (∑ i, ((X i).d + t * (X i).e)) + ∑ i, spectralExcess (1 / 10) ((hC i).add (hS i)) := by
      rw [Finset.sum_add_distrib]
      simp only [hw]
    rw [hsum] at h
    simpa only [neighborhood, hB, t] using h
  have hbudget : (∑ i, F i) ≤ (20 + 20 * (Δ : ℝ)) *
      ((∑ i, ((X i).d + t * (X i).e)) + (∑ i, (X i).w) +
        t * (draftDormant T C' S' (fun i => thresholdAt T (hC' i)) + ξ * edgeTrace (incoming E) C')) := by
    simp only [hw]
    exact covariance_clipping_budget (incoming E) Δ (Nat.cast_nonneg Δ)
      (fun i => by exact_mod_cast hE.indegree i) (outdegree_filter hE) ht.le
      (by linarith only [ht₁]) hξ (reg.xi_eps.trans reg.eps_one) reg.contact.le reg.contact_le
      (by linarith only [hκ]) (Finset.sum_nonneg fun i _ => hde i) hC hS hhi hB₀ hF
  have h := draft_compare_of_heat_clipping (incoming E) (Q := 3 / 20) (θ := 1 / 100)
    (Δ := Δ) (σ := sigma ε l T) (heat := heatLoss A) (clip := 1 / 32)
    (M := 20 + 20 * (Δ : ℝ)) hC' hS' ht ht₁ hξ (by positivity)
    (by linarith only [ht₁]) hκ reg.links.gamma_lo reg.links.gamma_hi reg.links.r_eq
    reg.contact reg.contact_le hc hz hcap hnoise (by norm_num) (by linarith only [ht₁])
    reg.t_eps reg.xi_eps reg.eps_one reg.sigma_pos reg.sigma_small hC₀
    (heatLoss_pos A) (heatLoss_le A) (heatLoss_mul A) (by norm_num) he₀ hsmall htc hloc hclip hbudget
  dsimp only at h ⊢
  refine h.trans_eq ?_
  simp only [edgeReserve, classCost, t, ξ]
  ring

end Networks.Heat
