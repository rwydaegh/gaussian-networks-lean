import Networks.CutConversePower
import Networks.CutCovarianceNetwork

/-! The time-shared input distribution meets the cut-set power constraint. -/

noncomputable section

namespace Networks.FullRelayChannel

variable {ι : Type} [Fintype ι] {n : ℕ} (H : FullRelayChannel ι) (c : RelayCode ι n)

theorem inputLaw_admissible [NeZero n] (hp : H.average c) : cutAdmissible (H.inputLaw c) :=
  ⟨inferInstance, H.inputLaw_coordinate_admissible c hp⟩

end Networks.FullRelayChannel
