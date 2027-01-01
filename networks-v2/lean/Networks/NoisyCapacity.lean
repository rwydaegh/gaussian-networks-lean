import Networks.CutCapacity
import Networks.CutSource
import Networks.NoisyGaussianNetwork

/-! Passing the Gaussian noisy-network-coding score to an operational gap. -/

noncomputable section

namespace Networks.FullRelayChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι)

theorem gaussianCutExperiment_independent_lower (S : Finset ι) :
    H.independentBits - (H.nodeCount : ℝ) / 2 ≤ (H.gaussianCutExperiment S).score := by
  have h := H.gaussianCutExperiment_score_lower S
  rw [← H.cast_cutDet S] at h
  have hs : H.cutBits S - (H.nodeCount : ℝ) / 2 ≤ (H.gaussianCutExperiment S).score := by
    simpa [cutBits, Real.logb, div_div, mul_comm (Real.log 2) 2] using h
  exact (sub_le_sub_right (H.independentBits_le S) _).trans hs

/-- The lower endpoint follows from achievability at all nonnegative rates
strictly below the Gaussian noisy-network-coding cut scores. Rates supplied
to the code are in nats. The endpoints shown here are in bits. -/
theorem capacities_bits_lower_of_noisy_coding
    (hcode : ∀ R : ℝ, 0 ≤ R →
      (∀ S : Finset ι, R < (H.gaussianCutExperiment S).score * Real.log 2) → H.achievable R) :
    H.independentBits - (H.nodeCount : ℝ) / 2 ≤ H.capacity / Real.log 2 ∧
      H.independentBits - (H.nodeCount : ℝ) / 2 ≤ H.averageCapacity / Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T := (H.independentBits - (H.nodeCount : ℝ) / 2) * Real.log 2
  have ha (R : ℝ) (hr : 0 ≤ R) (hlt : R < T) : H.achievable R :=
    hcode R hr (fun S => hlt.trans_le
      (mul_le_mul_of_nonneg_right (H.gaussianCutExperiment_independent_lower S) hlog.le))
  have hav := H.averageAchievable_bddAbove
  have hpk : BddAbove {R | H.achievable R} :=
    hav.mono (fun _ hr => H.averageAchievable_of_achievable hr)
  have hz : 0 ≤ H.capacity := le_csSup hpk H.zero_achievable
  have hz' : 0 ≤ H.averageCapacity :=
    le_csSup hav (H.averageAchievable_of_achievable H.zero_achievable)
  have hbelow (C : ℝ) (hc : 0 ≤ C) (hbound : ∀ R, H.achievable R → R ≤ C) : T ≤ C := by
    by_contra! h
    let R := (C + T) / 2
    have hr : H.achievable R := ha R (by dsimp [R]; linarith) (by dsimp [R]; linarith)
    have hb := hbound R hr
    dsimp [R] at hb
    linarith
  exact ⟨(le_div_iff₀ hlog).mpr (hbelow _ hz (fun _ hr => le_csSup hpk hr)),
    (le_div_iff₀ hlog).mpr (hbelow _ hz' (fun _ hr =>
      le_csSup hav (H.averageAchievable_of_achievable hr)))⟩

end Networks.FullRelayChannel
