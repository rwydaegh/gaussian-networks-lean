import Networks.EnumCompactQuant
import Networks.FullRelayModel

/-! Compact trajectories with simultaneous continuity of all rounding indices. -/

noncomputable section
namespace Networks.Enum

variable {ι : Type} [Fintype ι] {n : ℕ}

structure GoodCompact (H : FullRelayChannel ι) (c : RelayCode ι n)
    [TopologicalSpace c.M] (K : Set c.Sample) : Prop where
  compact : IsCompact K
  success : ∀ w ∈ K, c.decode (H.received c w) = w.1.1
  received : ContinuousOn (H.received c) K
  observed : ∀ i, ContinuousOn (fun w : c.Sample => H.toRelayChannel.observed c i w.1) K
  transmit : ∀ i, ContinuousOn (fun w : c.Sample => H.toRelayChannel.transmit c i w.1) K
  relayIndex : ∀ (i : ι) (t : Fin n) (k : ℕ),
    ContinuousOn (fun w : c.Sample => qIndex k (H.toRelayChannel.transmit c i w.1 t)) K

end Networks.Enum
