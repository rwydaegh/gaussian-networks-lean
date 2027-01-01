import Networks.GapAugEncodeCodec

/-! Relay labels do not change the operational capacity of a gain table. -/

noncomputable section

namespace Networks.RelayChannel

open Letters.Channel MeasureTheory ProbabilityTheory

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}

/-- Pull a channel back along a bijection of relay labels. -/
def pullback (e : ι ≃ κ) (H : RelayChannel κ) : RelayChannel ι where
  source i := H.source (e i)
  gain i j := H.gain (e i) (e j)
  sink i := H.sink (e i)
  level i := H.level (e i)
  acyclic i j := H.acyclic (e i) (e j)

variable (e : ι ≃ κ) (H : RelayChannel κ) (c : RelayCode κ n)

private def pullCode : RelayCode ι n where
  M := c.M
  send := c.send
  relay i := c.relay (e i)
  measurable_relay i := c.measurable_relay (e i)
  strict i := c.strict (e i)
  decode := c.decode
  measurable_decode := c.measurable_decode

private def baseEquiv : (pullCode e c).Base ≃ᵐ c.Base :=
  (MeasurableEquiv.refl c.M).prodCongr (MeasurableEquiv.piCongrLeft (fun _ => Space n) e)

set_option maxHeartbeats 600000 in
private theorem basePreserving :
    MeasurePreserving (baseEquiv e c) (pullCode e c).baseLaw c.baseLaw :=
  (MeasurePreserving.id _).prod (measurePreserving_piCongrLeft (fun _ => stdGaussian (Space n)) e)

private theorem transmit_pull (i : ι) (w : (pullCode e c).Base) :
    (pullback e H).transmit (pullCode e c) i w = H.transmit c (e i) (baseEquiv e c w) := by
  let L := fun i : ι => H.level (e i)
  suffices h : ∀ l i, L i = l →
      (pullback e H).transmit (pullCode e c) i w = H.transmit c (e i) (baseEquiv e c w) from
    h (L i) i rfl
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro i hi
    rw [transmit_eq, transmit_eq]
    change c.relay (e i) ((H.source (e i) : ℝ) • c.send w.1 +
      (∑ j : ι, (H.gain (e i) (e j) : ℝ) •
        (pullback e H).transmit (pullCode e c) j w) + w.2 i) =
      c.relay (e i) ((H.source (e i) : ℝ) • c.send w.1 +
        (∑ j : κ, (H.gain (e i) j : ℝ) • H.transmit c j (baseEquiv e c w)) +
        (baseEquiv e c w).2 (e i))
    have hnoise : (baseEquiv e c w).2 (e i) = w.2 i := by
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Space n) e w.2 i
    rw [hnoise, ← e.sum_comp (fun j => (H.gain (e i) j : ℝ) •
      H.transmit c j (baseEquiv e c w))]
    refine congrArg (fun S : Space n => c.relay (e i)
      ((H.source (e i) : ℝ) • c.send w.1 + S + w.2 i)) ?_
    apply Finset.sum_congr rfl
    intro j _
    by_cases hz : H.gain (e i) (e j) = 0
    · simp [hz]
    · have hlt : L j < l := hi ▸ H.acyclic (e i) (e j) hz
      rw [ih (L j) hlt j rfl]

private theorem received_pull (w : (pullCode e c).Sample) :
    (pullback e H).received (pullCode e c) w = H.received c (baseEquiv e c w.1, w.2) := by
  unfold received signal
  rw [← e.sum_comp (fun j => (H.sink j : ℝ) • H.transmit c j (baseEquiv e c w.1))]
  simp only [transmit_pull]
  rfl

private theorem error_pull :
    (pullback e H).error (pullCode e c) = H.error c := by
  let f : (pullCode e c).Sample → c.Sample := fun w => (baseEquiv e c w.1, w.2)
  have hp : MeasurePreserving f (pullCode e c).law c.law :=
    (basePreserving e c).prod (MeasurePreserving.id _)
  unfold error
  change _ = (c.law.real {w | c.decode (H.received c w) ≠ w.1.1})
  have he : {w | (pullCode e c).decode ((pullback e H).received (pullCode e c) w) ≠ w.1.1} =
      f ⁻¹' {w | c.decode (H.received c w) ≠ w.1.1} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, received_pull]
    rfl
  rw [he, measureReal_def, measureReal_def, hp.measure_preimage (H.measurable_failure c).nullMeasurableSet]

private theorem average_pull (h : H.average c) : (pullback e H).average (pullCode e c) := by
  refine ⟨h.1, fun i => ?_⟩
  let f : c.Base → ℝ := fun w => ‖H.transmit c (e i) w‖ ^ 2
  have he : (fun w => ‖(pullback e H).transmit (pullCode e c) i w‖ ^ 2) =
      f ∘ baseEquiv e c := by
    funext w
    rw [transmit_pull]
    rfl
  rw [he]
  refine ⟨(basePreserving e c).integrable_comp_of_integrable (h.2 (e i)).1, ?_⟩
  change (∫ w, f (baseEquiv e c w) ∂(pullCode e c).baseLaw) ≤ _
  rw [(basePreserving e c).integral_comp' f]
  exact (h.2 (e i)).2

private theorem achievable_pull {R : ℝ} (h : H.averageAchievable R) :
    (pullback e H).averageAchievable R := by
  refine ⟨h.1, fun ε hε N => ?_⟩
  obtain ⟨n, hn, hN, c, hpower, hrate, herr⟩ := h.2 ε hε N
  refine ⟨n, hn, hN, pullCode e c, average_pull e H c hpower, hrate, ?_⟩
  rwa [error_pull]

private theorem peakAchievable_pull {R : ℝ} (h : H.achievable R) :
    (pullback e H).achievable R := by
  refine ⟨h.1, fun ε hε N => ?_⟩
  obtain ⟨n, hn, hN, c, hpower, hrate, herr⟩ := h.2 ε hε N
  have hpeak : (pullCode e c).peak := ⟨hpower.1, fun i y => hpower.2 (e i) y⟩
  refine ⟨n, hn, hN, pullCode e c, hpeak, hrate, ?_⟩
  rwa [error_pull]

@[simp] theorem pullback_symm_pullback : pullback e.symm (pullback e H) = H := by
  cases H
  simp [pullback]

theorem capacity_pullback : (pullback e H).capacity = H.capacity := by
  unfold capacity
  congr 1
  ext R
  change (pullback e H).achievable R ↔ H.achievable R
  constructor
  · intro h
    simpa only [pullback_symm_pullback] using peakAchievable_pull e.symm (pullback e H) h
  · exact peakAchievable_pull e H

theorem averageCapacity_pullback : (pullback e H).averageCapacity = H.averageCapacity := by
  unfold averageCapacity
  congr 1
  ext R
  change (pullback e H).averageAchievable R ↔ H.averageAchievable R
  constructor
  · intro h
    have hr := achievable_pull e.symm (pullback e H) h
    simpa only [pullback_symm_pullback] using hr
  · exact achievable_pull e H

end Networks.RelayChannel

namespace Networks.GapAugEncode

theorem decodeOn_eq_pullback {ι : Type} [Fintype ι] (d : Network) (index : ι ≃ Fin d.1) :
    decodeOn d index = (decode d).pullback index := rfl

theorem decode_eq_pullback_decodeOn {ι : Type} [Fintype ι] (d : Network)
    (index : ι ≃ Fin d.1) :
    decode d = (decodeOn d index).pullback index.symm := by
  rw [decodeOn_eq_pullback, RelayChannel.pullback_symm_pullback]

theorem decodeOn_capacity {ι : Type} [Fintype ι] (d : Network) (index : ι ≃ Fin d.1) :
    (decodeOn d index).averageCapacity = (decode d).averageCapacity :=
  RelayChannel.averageCapacity_pullback index (decode d)

end Networks.GapAugEncode
