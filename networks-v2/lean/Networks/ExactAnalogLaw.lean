import Networks.ExactAnalogAWGN

/-! Marginal laws for the superposed and core error tests, under the uniform
packet law that also includes the optional branch. -/

noncomputable section
namespace Networks.Exact

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Operational

variable {k n b : ℕ} {L : PacketLengths k}

private theorem packet_fst :
    MeasurePreserving (Prod.fst : Packet L b → L.Message k)
      (Fano.uniform (Packet L b)) (Fano.uniform (L.Message k)) := by
  rw [uniform_prod_finite (L.Message k) (PayloadBits b)]
  exact measurePreserving_fst

private theorem packet_pair (h : L.privateLen ≤ L.parityLen) :
    MeasurePreserving (fun x : Packet L b => (packetPrivate h x, packetFresh x))
      (Fano.uniform (Packet L b)) (Fano.uniform (PairIndex L)) := by
  rw [uniform_prod_finite (PayloadBits L.privateLen) (PayloadBits L.freshLen)]
  exact (L.masked_law h k).comp packet_fst

/-- The measured J event has the same probability on the actual packet as
on the independent indices used to construct the superposed books. -/
theorem jointMiss_packet (h : L.privateLen ≤ L.parityLen)
    (X : Parity.Tx (PairIndex L) n)
    (dJ : JointRx (PayloadBits L.freshLen × Space n) (PayloadBits L.privateLen)) (l : ℝ) :
    (ExactLaw (Packet L b) n).real
      (jointMiss dJ (fun x => l • X.send (packetPrivate h x, packetFresh x))
        packetFresh (packetPrivate h)) =
    (ExactLaw (PairIndex L) n).real
      (jointMiss dJ (fun x => l • X.send x) Prod.snd Prod.fst) := by
  have hmap := (packet_pair (b := b) h).prod (MeasurePreserving.id (stdGaussian (Space n)))
  exact hmap.measureReal_preimage
    (measurable_jointMiss dJ (fun x : PairIndex L => l • X.send x) Prod.snd Prod.fst).nullMeasurableSet

/-- The measured Z event has the same law as the test on independent P, Q. -/
theorem pairMiss_packet (h : L.privateLen ≤ L.parityLen)
    (X : Parity.Tx (PairIndex L) n) (Y : Parity.Tx (PayloadBits L.freshLen) n)
    (dZ : Parity.Rx (PairIndex L) n) (l u : ℝ) :
    (ExactLaw (Packet L b) n).real
      (analogMiss dZ (fun x => l • X.send (packetPrivate h x, packetFresh x) +
        u • Y.send (packetFresh x)) (fun x => (packetPrivate h x, packetFresh x))) =
    (ExactLaw (PairIndex L) n).real
      (analogMiss dZ (fun x => l • X.send x + u • Y.send x.2) id) := by
  have hmap := (packet_pair (b := b) h).prod (MeasurePreserving.id (stdGaussian (Space n)))
  exact hmap.measureReal_preimage
    (measurable_analogMiss dZ
      (fun x : PairIndex L => l • X.send x + u • Y.send x.2) id).nullMeasurableSet

/-- Peak-limited core books and their error guarantee on the full packet,
including the branch bits. -/
theorem analog_ideal_core (H : ScalarIC (Fin k)) (v : Fin k → User n)
    (hv : ∀ i, (v i).energy 1) (hcard : ∀ i, Fintype.card (v i).M = 2 ^ L.core i) :
    ∃ (enc : (i : Fin k) → Parity.Tx (PayloadBits (L.core i)) n)
      (dec : (i : Fin k) → Parity.Rx (PayloadBits (L.core i)) n),
      ∀ t i : Fin k, (ExactLaw (Packet L b) n).real
        (analogMiss (dec i) (fun x => H.signal (fun j => (enc j).send (x.1.1 t j).1.1) i)
          (fun x => (x.1.1 t i).1.1)) ≤ H.jointError v := by
  obtain ⟨enc, dec, he, hd, htest⟩ := L.ideal_core H v hv hcard (m := k)
  refine ⟨fun i => ⟨enc i, he i⟩, fun i => ⟨dec i, hd i⟩, ?_⟩
  intro t i
  have hmap := (packet_fst (L := L) (b := b)).prod
    (MeasurePreserving.id (stdGaussian (Space n)))
  let B : Set (L.Message k × Space n) :=
    analogMiss (⟨dec i, hd i⟩ : Parity.Rx (PayloadBits (L.core i)) n)
      (fun x => H.signal (fun j => enc j (x.1 t j).1.1) i) (fun x => (x.1 t i).1.1)
  have hB : MeasurableSet B := measurable_analogMiss _ _ _
  exact (hmap.measureReal_preimage hB.nullMeasurableSet).le.trans (htest t i)

end Networks.Exact
