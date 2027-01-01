import Networks.CutEffective
import Networks.CutAlgorithm

/-! Error guarantees in bits per channel use for the serialized estimator. -/

namespace Networks.CutEffective

open Capacity GapAugEncode

/-- An externally prescribed gain ceiling may depend on the node count. -/
def estimateFor (G : ℕ → ℕ) (d : Network) : QCode :=
  estimateAt (d, G (nodeCount d))

theorem estimateFor_computable {G : ℕ → ℕ} (hG : Computable G) :
    Computable (estimateFor G) :=
  estimateAt_computable.comp (Computable.id.pair (hG.comp nodeCount_computable))

/-- The operational noisy-network-coding premise for the decoded channel.
The code rates in this premise are in nats per channel use. -/
abbrev CodingPremise (d : Network) : Prop :=
  ∀ R : ℝ, 0 ≤ R →
    (∀ S : Finset (Fin d.1), R < ((decodeFull d).gaussianCutExperiment S).score * Real.log 2) →
    (decodeFull d).achievable R

/-- With the operational coding premise, both decoded capacities are approximated
within the prescribed scale in bits per channel use. A zero ceiling gives zero
error, since the source has no nonzero gain. -/
theorem estimateAt_correct_of_coding (d : Network) (G : ℕ)
    (hg : (decodeFull d).gainBound G) (hcode : CodingPremise d) :
    |((estimateAt (d, G)).val : ℝ) - (decodeFull d).capacity / Real.log 2| ≤
        (GapScale.scale (nodeCount d) G : ℝ) ∧
      |((estimateAt (d, G)).val : ℝ) - (decodeFull d).averageCapacity / Real.log 2| ≤
        (GapScale.scale (nodeCount d) G : ℝ) := by
  by_cases h : G = 0
  · subst G
    have hu := (decodeFull d).capacities_bits_le_size_gain hg
    have hu' : (decodeFull d).capacity / Real.log 2 ≤ 0 ∧
        (decodeFull d).averageCapacity / Real.log 2 ≤ 0 := by
      simpa using hu
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hav := (decodeFull d).averageAchievable_bddAbove
    have hpk : BddAbove {R | (decodeFull d).achievable R} :=
      hav.mono (fun _ hR => (decodeFull d).averageAchievable_of_achievable hR)
    have hp : (decodeFull d).capacity / Real.log 2 = 0 :=
      le_antisymm hu'.1 (div_nonneg (le_csSup hpk (decodeFull d).zero_achievable) hlog)
    have ha : (decodeFull d).averageCapacity / Real.log 2 = 0 :=
      le_antisymm hu'.2 (div_nonneg
        (le_csSup hav ((decodeFull d).averageAchievable_of_achievable
          (decodeFull d).zero_achievable)) hlog)
    simp [estimateAt, GapScale.scale, nodeCount, hp, ha]
  · have hG : 1 ≤ G := Nat.one_le_iff_ne_zero.mpr h
    simpa only [estimateAt_val, decodeFull_nodeCount] using
      (decodeFull d).estimateBits_correct_of_coding hG hg hcode

/-- A computable size-dependent ceiling gives one total estimator with the
stated error on each table that satisfies its ceiling and the coding premise. -/
theorem estimateFor_correct_of_coding {G : ℕ → ℕ} (hG : Computable G) :
    Computable (estimateFor G) ∧ ∀ d : Network,
      (decodeFull d).gainBound (G (nodeCount d)) → CodingPremise d →
      |((estimateFor G d).val : ℝ) - (decodeFull d).capacity / Real.log 2| ≤
          (GapScale.scale (nodeCount d) (G (nodeCount d)) : ℝ) ∧
        |((estimateFor G d).val : ℝ) - (decodeFull d).averageCapacity / Real.log 2| ≤
          (GapScale.scale (nodeCount d) (G (nodeCount d)) : ℝ) :=
  ⟨estimateFor_computable hG, fun d hg hcode =>
    estimateAt_correct_of_coding d (G (nodeCount d)) hg hcode⟩

/-- The automatic gain ceiling gives the same guarantee without a supplied
gain-bound hypothesis. -/
theorem estimate_correct_of_coding (d : Network) (hcode : CodingPremise d) :
    |((estimate d).val : ℝ) - (decodeFull d).capacity / Real.log 2| ≤
        (GapScale.scale (nodeCount d) (gainCeiling d) : ℝ) ∧
      |((estimate d).val : ℝ) - (decodeFull d).averageCapacity / Real.log 2| ≤
        (GapScale.scale (nodeCount d) (gainCeiling d) : ℝ) :=
  estimateAt_correct_of_coding d (gainCeiling d) (gainCeiling_spec d) hcode

end Networks.CutEffective
