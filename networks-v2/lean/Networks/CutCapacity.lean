import Networks.CutEstimate

/-! Passing finite-code information estimates to operational capacities. -/

noncomputable section

namespace Networks.FullRelayChannel

variable {ι : Type} [Fintype ι] (H : FullRelayChannel ι)

/-- A uniform upper bound on the actual finite-code message information per
channel use bounds both operational capacities, in nats. -/
theorem capacities_le_of_finite_info {C : ℝ}
    (hC : ∀ (n : ℕ), 0 < n → ∀ c : RelayCode ι n, H.average c →
      H.messageInfo c / (n : ℝ) ≤ C) :
    H.capacity ≤ C ∧ H.averageCapacity ≤ C := by
  have hu : ∀ {R}, H.averageAchievable R → R ≤ C :=
    H.averageAchievable_le fun n hn c hc => (H.fano_per_use c).trans (hC n hn c hc)
  have hz := H.zero_achievable
  exact ⟨csSup_le ⟨0, hz⟩ (fun _ hr => hu (H.averageAchievable_of_achievable hr)),
    csSup_le ⟨0, H.averageAchievable_of_achievable hz⟩ (fun _ hr => hu hr)⟩

/-- The order bound on the error follows from the half-bit rounding estimate. -/
theorem estimateBits_error_le_scale [DecidableEq ι] {G : ℕ} {C : ℝ}
    (hG : 1 ≤ G) (hC : 0 ≤ C)
    (hsource : C ≤ Real.logb 2 (1 + (H.nodeCount : ℝ) * (G : ℝ) ^ 2) / 2)
    (hupper : C ≤ H.independentBits + (H.nodeCount : ℝ) / 2)
    (hlower : H.independentBits - (H.nodeCount : ℝ) / 2 ≤ C) :
    |(H.estimateBits G : ℝ) - C| ≤ (GapScale.scale H.nodeCount G : ℝ) := by
  have hn : 0 < H.nodeCount := by simp [nodeCount, CutIndex.nodeCount]
  have hf : 1 ≤ (GapScale.scale H.nodeCount G : ℝ) := by
    exact_mod_cast (GapScale.scale_pos hn hG : 0 < GapScale.scale H.nodeCount G)
  linarith [H.estimateBits_error hC hsource hupper hlower]

end Networks.FullRelayChannel
