import Networks.EnumNoise
import Networks.EnumClip
import Networks.FullRelayModel

/-!
A code may use arbitrary real books during the error analysis. Charge a
failure when any transmitted word exceeds the available energy. Append
silent symbols to supply that budget, then enforce it on every trajectory
by causal clipping. The decoder always uses the original books.
-/

noncomputable section

namespace Networks.NoisyPath

open Letters.Channel MeasureTheory ProbabilityTheory Networks.Enum

variable {ι : Type} {n : ℕ} (c : RelayCode ι n)

/-- Add one silent channel use at the end. -/
def extendOne : RelayCode ι (n+1) where
  M := c.M
  send a := pad (c.send a)
  relay i y := pad (c.relay i (dropLast y))
  measurable_relay i := measurable_pad.comp ((c.measurable_relay i).comp
    (dropLast.continuous_of_finiteDimensional.measurable))
  strict i t x y h := by
    cases t using Fin.lastCases with
    | last => simp only [pad_last]
    | cast j =>
      simp only [pad_castSucc]
      exact c.strict i j _ _ (fun s hs => h s.castSucc hs)
  decode y := c.decode (dropLast y)
  measurable_decode := c.measurable_decode.comp (dropLast.continuous_of_finiteDimensional.measurable)

/-- Apply a separate causal energy monitor at each transmitter. -/
def limited : RelayCode ι n where
  M := c.M
  send a := clip (c.send a)
  relay i y := clip (c.relay i y)
  measurable_relay i := (clip_measurable _).comp (c.measurable_relay i)
  strict i := clip_strict (c.strict i)
  decode := c.decode
  measurable_decode := c.measurable_decode

theorem limited_peak : (limited c).peak :=
  ⟨fun _ => clip_peak _, fun _ _ => clip_peak _⟩

@[simp] theorem dropLast_pad (x : Space n) : dropLast (pad x) = x := by
  ext i
  simp

variable [Fintype ι] (H : FullRelayChannel ι)

def bad (E : ℝ) : Set c.Sample :=
  {w | c.decode (H.received c w) ≠ w.1.1 ∨ E < ‖c.send w.1.1‖ ^ 2 ∨
    ∃ i, E < ‖H.toRelayChannel.transmit c i w.1‖ ^ 2}

theorem measurableSet_bad (E : ℝ) : MeasurableSet (bad c H E) := by
  change MeasurableSet ({w | c.decode (H.received c w) ≠ w.1.1} ∪
    ({w : c.Sample | E < ‖c.send w.1.1‖ ^ 2} ∪
      {w : c.Sample | ∃ i, E < ‖H.toRelayChannel.transmit c i w.1‖ ^ 2}))
  refine (H.measurable_failure c).union ((measurableSet_lt measurable_const
    (((measurable_of_finite c.send).comp measurable_fst.fst).norm.pow_const 2)).union ?_)
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (((H.toRelayChannel.measurable_transmit c i).comp measurable_fst).norm.pow_const 2)

def risk (E : ℝ) : ℝ := c.law.real (bad c H E)

def dropSample (w : (extendOne c).Sample) : c.Sample :=
  ((w.1.1, fun i => dropLast (w.1.2 i)), dropLast w.2)

theorem measurePreserving_dropSample :
    MeasurePreserving (dropSample c) (extendOne c).law c.law :=
  ((MeasurePreserving.id (Letters.Fano.uniform c.M)).prod
    (measurePreserving_pi (fun _ : ι => stdGaussian (Space (n+1)))
      (fun _ => stdGaussian (Space n)) (f := fun _ => dropLast)
      (fun _ => measurePreserving_dropLast n))).prod (measurePreserving_dropLast n)

theorem extendOne_transmit (G : RelayChannel ι) (w : (extendOne c).Sample) (i : ι) :
    G.transmit (extendOne c) i w.1 = pad (G.transmit c i (dropSample c w).1) := by
  induction i using WellFounded.induction (measure (fun i => G.level i)).wf with
  | h i ih =>
    rw [G.transmit_eq (extendOne c), G.transmit_eq c]
    change pad (c.relay i (dropLast (G.observed (extendOne c) i w.1))) = _
    apply congrArg pad
    apply congrArg (c.relay i)
    simp only [RelayChannel.observed, map_add, map_smul, map_sum]
    change (G.source i : ℝ) • dropLast (pad (c.send w.1.1)) + _ + _ = _
    rw [dropLast_pad]
    refine congrArg (fun z => (G.source i : ℝ) • c.send w.1.1 + z +
      dropLast (w.1.2 i)) (Finset.sum_congr rfl fun j _ => ?_)
    by_cases hj : G.gain i j = 0
    · simp [hj]
    rw [ih j (G.acyclic _ _ hj), dropLast_pad]

theorem extendOne_received (w : (extendOne c).Sample) :
    dropLast (H.received (extendOne c) w) = H.received c (dropSample c w) := by
  simp only [FullRelayChannel.received, FullRelayChannel.signal, RelayChannel.signal,
    map_add, map_smul, map_sum, extendOne_transmit c H.toRelayChannel w, dropLast_pad]
  change (H.direct : ℝ) • dropLast (pad (c.send w.1.1)) + _ + _ = _
  rw [dropLast_pad]
  rfl

theorem risk_extendOne (E : ℝ) : risk (extendOne c) H E = risk c H E := by
  unfold risk
  rw [← (measurePreserving_dropSample c).measureReal_preimage
    (measurableSet_bad c H E).nullMeasurableSet]
  apply congrArg (Measure.real _)
  ext w
  simp only [bad, Set.mem_preimage, Set.mem_ofPred_eq,
    extendOne_transmit c H.toRelayChannel w, pad_energy]
  change (c.decode (dropLast (H.received (extendOne c) w)) ≠ w.1.1 ∨
    E < ‖pad (c.send w.1.1)‖ ^ 2 ∨ _) ↔ _
  rw [extendOne_received, pad_energy]
  rfl

theorem limited_transmit (G : RelayChannel ι) (w : c.Sample)
    (hs : ‖c.send w.1.1‖ ^ 2 ≤ (n : ℝ))
    (hr : ∀ i, ‖G.transmit c i w.1‖ ^ 2 ≤ (n : ℝ)) (i : ι) :
    G.transmit (limited c) i w.1 = G.transmit c i w.1 := by
  induction i using WellFounded.induction (measure (fun i => G.level i)).wf with
  | h i ih =>
    have ho : G.observed (limited c) i w.1 = G.observed c i w.1 := by
      unfold RelayChannel.observed
      change (G.source i : ℝ) • clip (c.send w.1.1) + _ + _ = _
      rw [clip_eq hs]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : G.gain i j = 0
      · simp [hj]
      rw [ih j (G.acyclic _ _ hj)]
    refine (G.transmit_eq (limited c) i w.1).trans ?_
    change clip (c.relay i (G.observed (limited c) i w.1)) = _
    rw [ho, ← G.transmit_eq, clip_eq (hr i)]

theorem error_limited_le : H.error (limited c) ≤ risk c H n := by
  change c.law.real {w | c.decode (H.received (limited c) w) ≠ w.1.1} ≤ _
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  by_contra hn
  simp only [bad, Set.mem_ofPred_eq, not_or, not_not, not_lt, not_exists] at hn
  apply hw
  have he : H.received (limited c) w = H.received c w := by
    simp only [FullRelayChannel.received, FullRelayChannel.signal, RelayChannel.signal,
      limited_transmit c H.toRelayChannel w hn.2.1 hn.2.2]
    change (H.direct : ℝ) • clip (c.send w.1.1) + _ + _ = _
    rw [clip_eq hn.2.1]
  rw [he, hn.1]

/-- Every length at least the nominal length is available. The final
length doubles as the energy budget on every trajectory. -/
theorem exists_peak {k : ℕ} (hk : n ≤ k) :
    ∃ d : RelayCode ι k, d.peak ∧ Fintype.card d.M = Fintype.card c.M ∧
      H.error d ≤ risk c H k := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction a generalizing n with
  | zero => exact ⟨limited c, limited_peak c, rfl, error_limited_le c H⟩
  | succ a ih =>
    rw [show n + a.succ = (n+1) + a by omega]
    obtain ⟨d, hp, hc, he⟩ := ih (extendOne c) (Nat.le_add_right _ _)
    exact ⟨d, hp, hc, he.trans_eq (risk_extendOne c H _)⟩

end Networks.NoisyPath
