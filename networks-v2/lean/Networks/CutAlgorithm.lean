import Networks.CutSetEstimate
import Networks.NoisyCapacity

/-! Capacity approximation for the declared gain ceiling. -/

noncomputable section

namespace Networks.FullRelayChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι)

/-- The cut-set and source converses, together with the operational Gaussian
noisy-network-coding bound, give uniform error at most `F` bits. -/
theorem estimateBits_correct_of_coding {G : ℕ} (hG : 1 ≤ G) (hg : H.gainBound G)
    (hcode : ∀ R : ℝ, 0 ≤ R →
      (∀ S : Finset ι, R < (H.gaussianCutExperiment S).score * Real.log 2) → H.achievable R) :
    |(H.estimateBits G : ℝ) - H.capacity / Real.log 2| ≤ (GapScale.scale H.nodeCount G : ℝ) ∧
      |(H.estimateBits G : ℝ) - H.averageCapacity / Real.log 2| ≤
        (GapScale.scale H.nodeCount G : ℝ) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hav := H.averageAchievable_bddAbove
  have hpk : BddAbove {R | H.achievable R} :=
    hav.mono (fun _ hr => H.averageAchievable_of_achievable hr)
  have hz : 0 ≤ H.capacity := le_csSup hpk H.zero_achievable
  have hz' : 0 ≤ H.averageCapacity :=
    le_csSup hav (H.averageAchievable_of_achievable H.zero_achievable)
  have hs := H.capacities_bits_le_size_gain hg
  have hu := H.capacities_bits_le_independent
  have hl := H.capacities_bits_lower_of_noisy_coding hcode
  constructor
  · apply H.estimateBits_error_le_scale hG (div_nonneg hz hlog) _ hu.1 hl.1
    simpa [Real.logb, div_div, mul_comm (Real.log 2) 2] using hs.1
  · apply H.estimateBits_error_le_scale hG (div_nonneg hz' hlog) _ hu.2 hl.2
    simpa [Real.logb, div_div, mul_comm (Real.log 2) 2] using hs.2

end Networks.FullRelayChannel
