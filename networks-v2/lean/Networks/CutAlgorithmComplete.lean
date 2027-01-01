import Networks.CutEffectiveCapacity
import Networks.NoisyGaussianCoding

/-! Capacity approximation with the operational coding premise discharged. -/

noncomputable section

namespace Networks.FullRelayChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι)

/-- The independent-input minimum is at most half a bit per node above
both capacities, by the Gaussian noisy-network-coding construction. -/
theorem capacities_bits_lower_independent :
    H.independentBits - (H.nodeCount : ℝ) / 2 ≤ H.capacity / Real.log 2 ∧
      H.independentBits - (H.nodeCount : ℝ) / 2 ≤ H.averageCapacity / Real.log 2 :=
  H.capacities_bits_lower_of_noisy_coding (fun _ hR hcut => H.gaussian_noisy_achievable hR hcut)

/-- Before rounding, the independent-input estimate is within half a bit
per node under either power convention. -/
theorem independentBits_error :
    |H.independentBits - H.capacity / Real.log 2| ≤ (H.nodeCount : ℝ) / 2 ∧
      |H.independentBits - H.averageCapacity / Real.log 2| ≤ (H.nodeCount : ℝ) / 2 := by
  obtain ⟨hp, ha⟩ := H.capacities_bits_le_independent
  obtain ⟨hp', ha'⟩ := H.capacities_bits_lower_independent
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Both capacities lie within `F` bits per use of the computed estimate. -/
theorem estimateBits_correct {G : ℕ} (hG : 1 ≤ G) (hg : H.gainBound G) :
    |(H.estimateBits G : ℝ) - H.capacity / Real.log 2| ≤ (GapScale.scale H.nodeCount G : ℝ) ∧
      |(H.estimateBits G : ℝ) - H.averageCapacity / Real.log 2| ≤
        (GapScale.scale H.nodeCount G : ℝ) :=
  H.estimateBits_correct_of_coding hG hg (fun _ hR hcut => H.gaussian_noisy_achievable hR hcut)

end Networks.FullRelayChannel

namespace Networks.CutEffective

open Capacity GapAugEncode

/-- A computable size-dependent gain ceiling gives one total rational
estimator with a certified error for both power conventions. -/
theorem estimateFor_correct {G : ℕ → ℕ} (hG : Computable G) :
    Computable (estimateFor G) ∧ ∀ d : Network,
      (decodeFull d).gainBound (G (nodeCount d)) →
        |((estimateFor G d).val : ℝ) - (decodeFull d).capacity / Real.log 2| ≤
          (GapScale.scale (nodeCount d) (G (nodeCount d)) : ℝ) ∧
        |((estimateFor G d).val : ℝ) - (decodeFull d).averageCapacity / Real.log 2| ≤
          (GapScale.scale (nodeCount d) (G (nodeCount d)) : ℝ) :=
  ⟨estimateFor_computable hG, fun d hg => (estimateFor_correct_of_coding hG).2 d hg
    (fun _ hR hcut => (decodeFull d).gaussian_noisy_achievable hR hcut)⟩

/-- The estimator can also derive its own gain ceiling from the table. -/
theorem estimate_correct (d : Network) :
    |((estimate d).val : ℝ) - (decodeFull d).capacity / Real.log 2| ≤
        (GapScale.scale (nodeCount d) (gainCeiling d) : ℝ) ∧
      |((estimate d).val : ℝ) - (decodeFull d).averageCapacity / Real.log 2| ≤
        (GapScale.scale (nodeCount d) (gainCeiling d) : ℝ) :=
  estimate_correct_of_coding d (fun _ hR hcut => (decodeFull d).gaussian_noisy_achievable hR hcut)

end Networks.CutEffective
