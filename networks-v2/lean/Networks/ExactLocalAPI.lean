import Networks.BookAPI
import Networks.ExactTopology
import Networks.ExactIdeal

/-! The finite packet labels, peak-limited analogue books, and their ideal
one-observation error events for the exact relay channel. -/

noncomputable section
namespace Networks.Exact

open MeasureTheory ProbabilityTheory Letters Letters.Channel

variable {k n branch : ℕ} {L : PacketLengths k}

abbrev First (L : PacketLengths k) (i : Fin k) :=
  PayloadBits (L.core i) × PayloadBits (L.a - L.core i)

abbrev Second (L : PacketLengths k) (i : Fin k) :=
  PayloadBits (L.d - L.core i) × PayloadBits (L.core i)

abbrev Coherent (L : PacketLengths k) (i : Fin k) :=
  PayloadBits (L.core i) × PayloadBits (L.d - L.core i)

abbrev Bypass (L : PacketLengths k) (i : Fin k) :=
  PayloadBits (L.a - L.core i) × PayloadBits (L.core i)

abbrev PairIndex (L : PacketLengths k) :=
  PayloadBits L.privateLen × PayloadBits L.freshLen

abbrev Packet (L : PacketLengths k) (branch : ℕ) := L.Message k × PayloadBits branch

def packetParity (x : Packet L branch) : PayloadBits L.parityLen :=
  L.parityIndex (L.extras x.1.1)

def packetPrivate (h : L.privateLen ≤ L.parityLen) (x : Packet L branch) :
    PayloadBits L.privateLen :=
  L.privateIndex h (packetParity x) x.1.2.1

def packetFresh (x : Packet L branch) : PayloadBits L.freshLen := x.1.2.2

def packetCommon (h : L.privateLen ≤ L.parityLen) (x : Packet L branch) : L.Common :=
  L.commonIndex h (packetParity x) x.1.2.1 (packetFresh x)

def packetCoherent (x : Packet L branch) (t i : Fin k) : Coherent L i :=
  ((x.1.1 t i).1.1, (x.1.1 t i).2.1)

def packetBypass (x : Packet L branch) (t i : Fin k) : Bypass L i :=
  ((x.1.1 t i).1.2, (x.1.1 t i).2.2)

structure AnalogLink (α : Type) [MeasurableSpace α] (n : ℕ) where
  tx : Parity.Tx α n
  rx : Parity.Rx α n

structure JointRx (α β : Type) [MeasurableSpace α] [MeasurableSpace β] where
  read : α → β
  meas : Measurable read

/-- All indices on the ordinary links are clipped Gaussian books. At D the
two relays H and U use the same coherent book. At J the decoder receives
the already decoded fresh index along with the residual observation. -/
structure AnalogBooks (k n : ℕ) (L : PacketLengths k) (branch : ℕ) where
  gateA : Fin k → (i : Fin k) → AnalogLink (First L i) n
  gateB : Fin k → (i : Fin k) → AnalogLink (Second L i) n
  common : AnalogLink L.Common n
  coherent : Fin k → (i : Fin k) → AnalogLink (Coherent L i) n
  bypass : Fin k → (i : Fin k) → AnalogLink (Bypass L i) n
  branchLink : AnalogLink (PayloadBits branch) n
  X : Parity.Tx (PairIndex L) n
  Y : Parity.Tx (PayloadBits L.freshLen) n
  J : JointRx (PayloadBits L.freshLen × Space n) (PayloadBits L.privateLen)
  Z : Parity.Rx (PairIndex L) n
  enc : (i : Fin k) → Parity.Tx (PayloadBits (L.core i)) n
  dec : (i : Fin k) → Parity.Rx (PayloadBits (L.core i)) n

def analogMiss {M α : Type} [MeasurableSpace α] (rx : Parity.Rx α n)
    (signal : M → Space n) (label : M → α) : Set (M × Space n) :=
  {w | rx.read (signal w.1 + w.2) ≠ label w.1}

theorem measurable_analogMiss {M α : Type} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (rx : Parity.Rx α n)
    (signal : M → Space n) (label : M → α) : MeasurableSet (analogMiss rx signal label) :=
  (measurableSet_eq_fun
    (rx.meas.comp (((measurable_of_finite signal).comp measurable_fst).add measurable_snd))
    ((measurable_of_finite label).comp measurable_fst)).compl

def linkMiss {M α : Type} [MeasurableSpace α] (link : AnalogLink α n) (g : ℝ)
    (label : M → α) : Set (M × Space n) :=
  analogMiss link.rx (fun x => g • link.tx.send (label x)) label

def jointMiss {M α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (rx : JointRx (β × Space n) α) (signal : M → Space n)
    (side : M → β) (label : M → α) : Set (M × Space n) :=
  {w | rx.read (side w.1, signal w.1 + w.2) ≠ label w.1}

theorem measurable_jointMiss {M α β : Type} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β]
    (rx : JointRx (β × Space n) α) (signal : M → Space n)
    (side : M → β) (label : M → α) : MeasurableSet (jointMiss rx signal side label) :=
  (measurableSet_eq_fun
    (rx.meas.comp (((measurable_of_finite side).comp measurable_fst).prodMk
      (((measurable_of_finite signal).comp measurable_fst).add measurable_snd)))
    ((measurable_of_finite label).comp measurable_fst)).compl

namespace AnalogBooks

variable (B : AnalogBooks k n L branch)
variable (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
variable (h : L.privateLen ≤ L.parityLen)

/-- Test an analogue decoder on the intended signal and just the receiver's
physical noise. The digital peelers are handled separately by a norm bound. -/
def event : Option (Node k (Fin k)) → Set (Packet L branch × Space n)
  | some (.A t i) => linkMiss (B.gateA t i) G.e (fun x => (x.1.1 t i).1)
  | some (.B t i) => linkMiss (B.gateB t i) G.dg (fun x => (x.1.1 t i).2)
  | some .W => linkMiss B.common G.b (packetCommon h)
  | some .J => jointMiss B.J
      (fun x => (G.l : ℝ) • B.X.send (packetPrivate h x, packetFresh x))
      packetFresh (packetPrivate h)
  | some .Z => analogMiss B.Z
      (fun x => (G.l : ℝ) • B.X.send (packetPrivate h x, packetFresh x) +
        (G.mu : ℝ) • B.Y.send (packetFresh x))
      (fun x => (packetPrivate h x, packetFresh x))
  | some (.U t i) => analogMiss (B.dec i)
      (fun x => H.signal (fun j => (B.enc j).send (x.1.1 t j).1.1) i)
      (fun x => (x.1.1 t i).1.1)
  | some (.D t i) => linkMiss (B.coherent t i) G.dg (fun x => packetCoherent x t i)
  | some (.Lout t i) => linkMiss (B.bypass t i) G.e (fun x => packetBypass x t i)
  | some .branch => linkMiss B.branchLink g Prod.snd
  | _ => ∅

theorem measurable_event (i : Option (Node k (Fin k))) :
    MeasurableSet (B.event H G g h i) := by
  rcases i with _ | i
  · exact MeasurableSet.empty
  cases i <;> simp only [event, linkMiss] <;>
    first | apply measurable_analogMiss | apply measurable_jointMiss | exact MeasurableSet.empty

end AnalogBooks
end Networks.Exact
