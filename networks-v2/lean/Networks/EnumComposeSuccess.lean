import Networks.EnumComposeCode
import Networks.EnumNoise
import Networks.FullRelayModel

/-! A pointwise comparison with nominal independent blocks, followed by
the probability bound for the actual clipped transmission. -/

noncomputable section

namespace Networks.Enum

open Letters.Channel MeasureTheory

variable {ι : Type} [Fintype ι] {n B : ℕ} (H : FullRelayChannel ι)
    (c : RelayCode ι n) (C : OuterBook c.M B)

def estimates (a : Fin B → c.M) (z : Fin B → Noise ι n) : Fin B → c.M :=
  fun b => c.decode (H.received c ((a b, (z b).1), (z b).2))

/-- The receiving end sees the nominal estimated symbols whenever no
transmitter has to stop. The source may have a direct link to the sink. -/
theorem compose_decode (a : ↥C.words) (z : Noise ι (B * (n + 1)))
    (hs : (∑ b, ‖c.send (a.1 b)‖ ^ 2) ≤ ((n : ℝ) + 1) * B)
    (hr : ∀ i, (∑ b, ‖H.toRelayChannel.transmit c i (a.1 b, (splitNoise z b).1)‖ ^ 2) ≤
      ((n : ℝ) + 1) * B) :
    (compose c C).decode (H.received (compose c C) ((a, z.1), z.2)) =
      C.decode (estimates H c a.1 (splitNoise z)) := by
  change C.decode (fun b => c.decode (part b (H.received (compose c C) ((a, z.1), z.2)))) = _
  apply congrArg C.decode
  funext b
  simp only [estimates, FullRelayChannel.received, FullRelayChannel.signal, RelayChannel.signal,
    map_add, map_smul, map_sum, compose_send c C a hs,
    compose_transmit c C a hs H.toRelayChannel z.1 hr, splitNoise]

/-- Every retained message is allowed the same error bound. -/
theorem error_le_of_conditional {ε : ℝ}
    (h : ∀ a : c.M, (noiseLaw ι n).real {z | c.decode (H.received c ((a, z.1), z.2)) ≠ a} ≤ ε) :
    H.error c ≤ ε := by
  let E : Set (c.M × Noise ι n) :=
    {p | c.decode (H.received c ((p.1, p.2.1), p.2.2)) ≠ p.1}
  have hE : MeasurableSet E := (H.measurable_failure c).preimage
    (measurePreserving_unassoc c).measurable
  have he : H.error c = ((Letters.Fano.uniform c.M).prod (noiseLaw ι n)).real E :=
    (measurePreserving_reassoc c).measureReal_preimage hE.nullMeasurableSet
  rw [he, measureReal_def, Measure.prod_apply hE, Letters.Fano.uniform, lintegral_smul_measure,
    smul_eq_mul, lintegral_count, tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), mul_comm,
    ← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := c.M))]
  exact (Finset.sum_le_sum (s := Finset.univ) fun a _ => h a).trans_eq (by simp [mul_comm])

/-- An exceptional set may include both decoder errors and energy overflow.
Only its probability under the original independent noise law is used. -/
theorem compose_error_le {ε : ℝ}
    (bad : (Fin B → c.M) → Set (Fin B → Noise ι n))
    (hm : ∀ a, MeasurableSet (bad a))
    (hp : ∀ a : ↥C.words, (Measure.pi (fun _ : Fin B => noiseLaw ι n)).real (bad a.1) ≤ ε)
    (hs : ∀ (a : ↥C.words) (z : Fin B → Noise ι n), z ∉ bad a.1 →
      (∑ b, ‖c.send (a.1 b)‖ ^ 2) ≤ ((n : ℝ) + 1) * B)
    (hr : ∀ (a : ↥C.words) (z : Fin B → Noise ι n), z ∉ bad a.1 → ∀ i,
      (∑ b, ‖H.toRelayChannel.transmit c i (a.1 b, (z b).1)‖ ^ 2) ≤ ((n : ℝ) + 1) * B)
    (hd : ∀ (a : ↥C.words) (z : Fin B → Noise ι n), z ∉ bad a.1 →
      C.decode (estimates H c a.1 z) = a) :
    H.error (compose c C) ≤ ε := by
  apply error_le_of_conditional
  intro a
  refine le_trans ?_ (hp a)
  rw [← (measurePreserving_splitNoise ι B n).measureReal_preimage (hm a.1).nullMeasurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  by_contra hgood
  exact hz ((compose_decode H c C a z (hs a _ hgood) (hr a _ hgood)).trans (hd a _ hgood))

end Networks.Enum
