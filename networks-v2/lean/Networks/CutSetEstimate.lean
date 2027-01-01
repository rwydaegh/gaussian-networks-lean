import Networks.CutCapacity
import Networks.CutConverse

/-! Independent-input estimate of the actual one-use cut-set objective. -/

noncomputable section

namespace Networks.FullRelayChannel

open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι)

/-- The cut-set supremum uses one common joint input law across all cuts.
It is at most the minimum independent-input value plus half a bit per node. -/
theorem cutSetBits_le_independent :
    H.cutSetBits ≤ H.independentBits + (H.nodeCount : ℝ) / 2 := by
  obtain ⟨S, hS⟩ := H.exists_independentBits_eq
  have hn : cutInDim S ≤ H.nodeCount := by
    change Fintype.card (CutIndex.Input S) ≤ CutIndex.nodeCount ι
    rw [← CutIndex.card_input_add_output S]
    omega
  have hr : (cutInDim S : ℝ) ≤ (H.nodeCount : ℝ) := by exact_mod_cast hn
  rw [hS]
  exact (H.cutSetBits_le_cut S).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right hr (by norm_num)))

/-- Both operational capacities in bits are bounded by the cut-set supremum. -/
theorem capacities_bits_le_cutSet :
    H.capacity / Real.log 2 ≤ H.cutSetBits ∧ H.averageCapacity / Real.log 2 ≤ H.cutSetBits := by
  have hinfo (n : ℕ) (hn : 0 < n) (c : RelayCode ι n) (hc : H.average c) :
      H.messageInfo c / (n : ℝ) ≤ H.cutSet.toReal := by
    let inst : NeZero n := ⟨hn.ne'⟩
    have hcut : ENNReal.ofReal (H.messageInfo c / (n : ℝ)) ≤ H.cutSet :=
      (le_iInf (H.messageInfo_le_cutInformation c hc)).trans
        (H.cutSet_ge (H.inputLaw_admissible c hc))
    have h := ENNReal.toReal_mono H.cutSet_finite hcut
    have hp : 0 ≤ H.messageInfo c / (n : ℝ) := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      unfold messageInfo
      exact ENNReal.toReal_nonneg
    rwa [ENNReal.toReal_ofReal hp] at h
  have h := H.capacities_le_of_finite_info hinfo
  exact ⟨div_le_div_of_nonneg_right h.1 (Real.log_nonneg (by norm_num)),
    div_le_div_of_nonneg_right h.2 (Real.log_nonneg (by norm_num))⟩

/-- The operational upper endpoint of the independent-input estimate. -/
theorem capacities_bits_le_independent :
    H.capacity / Real.log 2 ≤ H.independentBits + (H.nodeCount : ℝ) / 2 ∧
      H.averageCapacity / Real.log 2 ≤ H.independentBits + (H.nodeCount : ℝ) / 2 :=
  ⟨H.capacities_bits_le_cutSet.1.trans H.cutSetBits_le_independent,
    H.capacities_bits_le_cutSet.2.trans H.cutSetBits_le_independent⟩

end Networks.FullRelayChannel
