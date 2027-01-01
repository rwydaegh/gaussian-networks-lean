import Networks.ICSumAppendLaw
import Networks.ICSumBound
import Networks.ICSumConverse

/-! Exact scalar sum capacity after adjoining an independent Gaussian link. -/

noncomputable section

namespace Networks.ScalarIC

variable {ι : Type} [Fintype ι]

/-- If the simultaneous core rates have a matching dependence bound, an
independent unit-power sender adds exactly the Gaussian link capacity under
either energy convention. All senders use the same increasing lengths. -/
theorem adjoin_sum (H : ScalarIC ι) (g : ℚ) (hg : 0 < g) {R : ι → ℝ} {K : ℝ}
    (hR : R ∈ H.region) (hp : H.DependencePrice (∑ i, R i) K) :
    (H.adjoin g).sumCapacity = ∑ i, R i + Real.log (1 + (g:ℝ)^2) / 2 ∧
    (H.adjoin g).averageSumCapacity = ∑ i, R i + Real.log (1 + (g:ℝ)^2) / 2 := by
  let G := H.adjoin g
  let D := Real.log (1 + (g : ℝ)^2) / 2
  have hd : G.DirectBound := G.directBound
  have hlink (S : Option ι → ℝ) (hS : S ∈ G.averageRegion) : S none ≤ D := by
    simpa only [G, adjoin, Rat.cast_one, mul_one] using hd.rate_le hS none
  let total := fun S : Option ι → ℝ => ∑ i, S i
  have hb : ∀ y ∈ total '' G.averageRegion, y ≤ ∑ i, R i + D := by
    rintro _ ⟨S, hS, rfl⟩
    rw [show total S = S none + ∑ i, S (some i) from Fintype.sum_option S, add_comm]
    exact add_le_add (H.sum_rate_le_average hp (H.adjoin_restrict g hS)) (hlink S hS)
  have he : (∑ i, R i) + D ∈ total '' G.region := by
    refine ⟨_, H.adjoin_mem g hg hR, ?_⟩
    unfold total
    rw [Fintype.sum_option, add_comm]
    rfl
  have hs : total '' G.region ⊆ total '' G.averageRegion :=
    Set.image_mono G.region_subset_averageRegion
  have hgreatest : IsGreatest (total '' G.averageRegion) ((∑ i, R i) + D) := ⟨hs he, hb⟩
  have hpeak : IsGreatest (total '' G.region) ((∑ i, R i) + D) :=
    ⟨he, fun y hy => hb y (hs hy)⟩
  exact ⟨hpeak.csSup_eq, hgreatest.csSup_eq⟩

end Networks.ScalarIC

#print axioms Networks.ScalarIC.adjoin_sum
