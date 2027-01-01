import Networks.NoisyTrajectoryLetters
import Networks.FullRelayModel

namespace Networks.NoisyCover

open NoisyTrajectory
open scoped NNReal

variable {ι : Type} [Fintype ι] (H : FullRelayChannel ι)

theorem gain_self_eq_zero (i : ι) : H.gain i i = 0 := by
  by_contra h
  exact (lt_irrefl _) (H.acyclic i i h)

/-- Proposal variance includes signal contributions, unit physical noise and unit quantization
noise. The acyclic channel has zero diagonal gain. -/
noncomputable def proposalVariance (i : ι) : ℝ≥0 :=
  2 + ((H.source i : ℝ)^2).toNNReal + ∑ j, ((H.gain i j : ℝ)^2).toNNReal

theorem two_le_proposalVariance (i : ι) : 2 ≤ proposalVariance H i := by
  unfold proposalVariance
  exact le_self_add.trans le_self_add

theorem proposalVariance_ne_zero (i : ι) : proposalVariance H i ≠ 0 :=
  (zero_lt_two.trans_le (two_le_proposalVariance H i)).ne'

noncomputable def relayMean (i : ι) (w : RawLetter ι) : ℝ :=
  (H.source i : ℝ) * w.2.1 + ∑ j, (H.gain i j : ℝ) * w.2.2 j

noncomputable def relayObservation (i : ι) (w : RawLetter ι) : ℝ :=
  relayMean H i w + w.1.1 i

noncomputable def relayReproduction (i : ι) (w : Letter ι) : ℝ :=
  relayObservation H i w.1 + w.2 i

end Networks.NoisyCover
