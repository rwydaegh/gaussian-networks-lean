import Networks.EnumLLN
import Networks.EnumNoise
import Networks.FullRelayModel

/-! The finite list of costs for one relay block. The error test uses
the actual decoder, and all relay energies are measured before clipping. -/

noncomputable section

namespace Networks.EnumLLN

open Networks.Enum MeasureTheory Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {n : ℕ} (H : FullRelayChannel ι) (c : RelayCode ι n)

/-- Count decoding failures and monitor source and relay energies separately. -/
def g : Option (Option ι) → c.M × Noise ι n → ℝ
  | none => {x : c.M × Noise ι n | c.decode (H.received c ((x.1, x.2.1), x.2.2)) ≠ x.1}.indicator 1
  | some none => fun x => ‖c.send x.1‖ ^ 2
  | some (some i) => fun x => ‖H.toRelayChannel.transmit c i (x.1, x.2.1)‖ ^ 2

/-- Each silent symbol supplies one unit of slack at every transmitter. -/
def r (n : ℕ) (t : ℝ) : Option (Option ι) → ℝ
  | none => t
  | some _ => (n : ℝ) + 1

private theorem failure_measurable : MeasurableSet
    {x : c.M × Noise ι n | c.decode (H.received c ((x.1, x.2.1), x.2.2)) ≠ x.1} :=
  (H.measurable_failure c).preimage (measurePreserving_unassoc c).measurable

theorem hm (i : Option (Option ι)) : Measurable (g H c i) := by
  rcases i with _ | (_ | i)
  · exact measurable_const.indicator (failure_measurable H c)
  · exact (((measurable_of_finite c.send).comp measurable_fst).norm.pow_const 2)
  · exact (((H.toRelayChannel.measurable_transmit c i).comp
      (measurable_fst.prodMk measurable_snd.fst)).norm.pow_const 2)

private theorem base_preserving :
    MeasurePreserving (fun x : c.M × Noise ι n => (x.1, x.2.1))
      ((Letters.Fano.uniform c.M).prod (noiseLaw ι n)) c.baseLaw :=
  measurePreserving_fst.comp (measurePreserving_unassoc c)

theorem integrable (hc : H.average c) (i : Option (Option ι)) :
    Integrable (g H c i) ((Letters.Fano.uniform c.M).prod (noiseLaw ι n)) := by
  rcases i with _ | (_ | i)
  · exact (integrable_const (1 : ℝ)).indicator (failure_measurable H c)
  · have hs : Integrable (fun a => ‖c.send a‖ ^ 2) (Letters.Fano.uniform c.M) :=
      Integrable.of_finite
    exact measurePreserving_fst.integrable_comp_of_integrable hs
  · exact (base_preserving c).integrable_comp_of_integrable (hc.2 i).1

theorem mean_lt {t : ℝ} (hc : H.average c) (ht : H.error c < t) (i : Option (Option ι)) :
    (∫ x, g H c i x ∂(Letters.Fano.uniform c.M).prod (noiseLaw ι n)) < r n t i := by
  rcases i with _ | (_ | i)
  · rw [g, integral_indicator_one (failure_measurable H c)]
    unfold FullRelayChannel.error at ht
    rw [← (measurePreserving_unassoc c).map_eq,
      map_measureReal_apply (measurePreserving_unassoc c).measurable (H.measurable_failure c)] at ht
    exact ht
  · have hs : Integrable (fun a => ‖c.send a‖ ^ 2) (Letters.Fano.uniform c.M) :=
      Integrable.of_finite
    have hp : MeasurePreserving Prod.fst ((Letters.Fano.uniform c.M).prod (noiseLaw ι n))
        (Letters.Fano.uniform c.M) := measurePreserving_fst
    exact (hp.hasLaw.integral_comp hs.aestronglyMeasurable).trans_lt
      (hc.1.trans_lt (lt_add_one _))
  · exact ((base_preserving c).hasLaw.integral_comp (hc.2 i).1.aestronglyMeasurable).trans_lt
      ((hc.2 i).2.trans_lt (lt_add_one _))

/-- Uniform words make the fraction of failures and every total energy
pass their respective tests with probability tending to one. -/
theorem upper_relay {t : ℝ} (hc : H.average c) (ht : H.error c < t) :
    Tendsto (fun B : ℕ =>
      (∑ w : Fin B → c.M, (Measure.pi (fun _ : Fin B => noiseLaw ι n)).real
        {z | ∃ i, r n t i * (B : ℝ) < ∑ b, g H c i (w b, z b)}) /
        (Fintype.card (Fin B → c.M) : ℝ)) atTop (𝓝 0) :=
  upper (hm H c) (integrable H c hc) (mean_lt H c hc ht)

end Networks.EnumLLN
