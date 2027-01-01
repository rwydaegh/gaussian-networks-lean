import Networks.EnumCompact

/-! Each rounded symbol takes finitely many values on the compact sample set.
The fibers are both open and closed in that set, also at rounding thresholds. -/

noncomputable section
namespace Networks.Enum

variable {ι : Type} [Fintype ι] {n : ℕ} {H : FullRelayChannel ι} {c : RelayCode ι n}
    [TopologicalSpace c.M] {K : Set c.Sample}

namespace GoodCompact

theorem relayQ (h : GoodCompact H c K) (i : ι) (t : Fin n) (k : ℕ) :
    ContinuousOn (fun w : c.Sample => q k (H.toRelayChannel.transmit c i w.1 t)) K :=
  (continuous_of_discreteTopology (f := fun z : ℤ => (z : ℚ) / ((k : ℚ) + 1))).comp_continuousOn
    (h.relayIndex i t k)

theorem relayQ_finite (h : GoodCompact H c K) (i : ι) (t : Fin n) (k : ℕ) :
    ((fun w : c.Sample => q k (H.toRelayChannel.transmit c i w.1 t)) '' K).Finite := by
  have hf := (h.compact.image_of_continuousOn (h.relayIndex i t k)).finite_of_discrete
  exact (hf.image (fun z : ℤ => (z : ℚ) / ((k : ℚ) + 1))).subset
    (fun _ ⟨w, hw, hq⟩ => ⟨_, ⟨w, hw, rfl⟩, hq⟩)

theorem relayQ_clopen (h : GoodCompact H c K) (i : ι) (t : Fin n) (k : ℕ) (u : Set ℚ) :
    IsClopen {w : K | q k (H.toRelayChannel.transmit c i w.val.1 t) ∈ u} :=
  (isClopen_discrete {z : ℤ | (z : ℚ) / ((k : ℚ) + 1) ∈ u}).preimage
    (h.relayIndex i t k).domRestrict

variable [DiscreteTopology c.M]
omit [Fintype ι]

theorem sourceIndex (t : Fin n) (k : ℕ) :
    Continuous (fun w : c.Sample => qIndex k (c.send w.1.1 t)) :=
  (continuous_of_discreteTopology (f := fun a : c.M => qIndex k (c.send a t))).comp
    (continuous_fst.comp continuous_fst)

theorem sourceQ (t : Fin n) (k : ℕ) :
    Continuous (fun w : c.Sample => q k (c.send w.1.1 t)) :=
  (continuous_of_discreteTopology (f := fun a : c.M => q k (c.send a t))).comp
    (continuous_fst.comp continuous_fst)

omit [DiscreteTopology c.M] [TopologicalSpace c.M] in
theorem sourceQ_finite (t : Fin n) (k : ℕ) :
    (Set.range (fun w : c.Sample => q k (c.send w.1.1 t))).Finite :=
  (Set.finite_range (fun a : c.M => q k (c.send a t))).subset
    (fun _ ⟨w, hw⟩ => ⟨w.1.1, hw⟩)

theorem sourceQ_clopen (t : Fin n) (k : ℕ) (u : Set ℚ) :
    IsClopen {w : K | q k (c.send w.val.1.1 t) ∈ u} :=
  (isClopen_discrete {z : ℤ | (z : ℚ) / ((k : ℚ) + 1) ∈ u}).preimage
    ((sourceIndex (c := c) t k).comp continuous_subtype_val)

end GoodCompact
end Networks.Enum
