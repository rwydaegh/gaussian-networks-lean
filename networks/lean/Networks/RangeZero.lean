import Networks.RelayModel

/-! Zero capacity when the sink receives only independent Gaussian noise. -/

noncomputable section

namespace Networks.Range

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel

variable {ι : Type} [Fintype ι]

/-- Setting every gain into the sink to zero gives zero capacity under
both power conventions. -/
theorem zero_sink (H : RelayChannel ι) (h : ∀ i, H.sink i = 0) :
    H.capacity = 0 ∧ H.averageCapacity = 0 := by
  apply H.capacity_eq_of_bounds H.zero_achievable
  intro n _ c _
  have hreceived (w : c.Sample) : H.received c w = w.2 := by
    simp [RelayChannel.received, RelayChannel.signal, h]
  have houtput : H.messageOutput c =
      (Letters.Fano.uniform c.M).prod (stdGaussian (Space n)) := by
    simp only [RelayChannel.messageOutput, hreceived, RelayCode.law]
    change (c.baseLaw.prod (stdGaussian (Space n))).map (Prod.map Prod.fst id) = _
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, c.message_law, Measure.map_id]
  simp [RelayChannel.messageInfo, houtput]

end Networks.Range
