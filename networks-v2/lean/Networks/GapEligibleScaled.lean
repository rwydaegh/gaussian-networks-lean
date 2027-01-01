import Networks.GapSelected
import Networks.GapAugEncodeFull

/-! Check all input restrictions on the actual serialized hard instances. -/

noncomputable section

namespace Networks.GapSelected

open GapCore GapScaled

/-- The selected encoded instances already have bounded-depth, nonnegative
dyadic links. The ceiling applies to all links at their exact node count. -/
def Eligible (G : ℕ → ℕ) (lower : ℕ) (d : GapAugEncode.Network) : Prop :=
  let H := GapAugEncode.decodeFull d
  lower ≤ GapAugEncode.nodeCount d ∧ H.gainBound (G (GapAugEncode.nodeCount d)) ∧
  (∀ v, H.level v ≤ 6) ∧ DyadicGain H.direct ∧ (∀ v, DyadicGain (H.source v)) ∧
    (∀ v, DyadicGain (H.sink v)) ∧ ∀ v u, DyadicGain (H.gain v u)

variable {L D : ℕ} (F : HardFamily L D) (A : Ceiling)
  (a : PriceGap.Data L D) (g : Gates a F.defect)

def index (e : ℕ) : Gap.AugNode (m F A e) (p F A e) (UserIndex F A e) ≃
    Fin ((build F A a g e).1) :=
  GapAugEncode.relayIndex (r F A e) (F.count e) L (m F A e) (p F A e)

theorem decodeFullOn_eq (hL : 0 < L) (e : ℕ) :
    GapAugEncode.decodeFullOn (build F A a g e) (index F A a g e) =
      (network F A a g hL e).withDirect 0 :=
  GapAugEncode.decodeFullOn_encode F.access a.links g.gain e (r_pos F A hL e) (F.count_pos e) hL

theorem full_relabel (hL : 0 < L) (e : ℕ) :
    GapAugEncode.decodeFull (build F A a g e) =
      ((network F A a g hL e).withDirect 0).pullback (index F A a g e).symm := by
  rw [GapAugEncode.decodeFull_eq_pullback_decodeFullOn _ (index F A a g e), decodeFullOn_eq F A a g hL]

theorem build_full_capacity (hL : 0 < L) (e : ℕ) :
    (GapAugEncode.decodeFull (build F A a g e)).averageCapacity = (network F A a g hL e).averageCapacity :=
  GapAugEncode.decodeFull_capacity F.access a.links g.gain e (r_pos F A hL e) (F.count_pos e) hL

theorem build_peak_capacity (hL : 0 < L) (e : ℕ) :
    (GapAugEncode.decodeFull (build F A a g e)).capacity = (network F A a g hL e).capacity :=
  GapAugEncode.decodeFull_peak_capacity F.access a.links g.gain e (r_pos F A hL e) (F.count_pos e) hL

theorem build_eligible (hL : 0 < L) (e : ℕ) : Eligible A.G A.lower (build F A a g e) := by
  have hEnd (hm : m F A e = 0) :
      Gap.endpointGain (Fintype.card (UserIndex F A e)) ≤ (A.G (N F A e) : ℚ) := by
    rw [user_card F A e]
    have hb := selected_ceiling A.G A.lower (k₀ F e) hm
    simpa [Gap.endpointGain, GapScale.terminalGain, k, N] using
      (show (GapScale.terminalGain (k F A e) : ℚ) ≤ A.G (N F A e) by exact_mod_cast hb)
  have hBounds := Gap.aug_gain_abs_le (channel (graph F A e) a.links) g.ofUser (focus F A hL e)
    (m F A e) (p F A e) (fun i => g.abs_le_one i.2) (a.gain_abs_le_one (graph F A e))
    (show (1 : ℚ) ≤ A.G (N F A e) by exact_mod_cast A.positive _) hEnd
  have hdy := Gap.aug_dyadic (channel (graph F A e) a.links) g.ofUser (focus F A hL e)
    (m F A e) (p F A e) (fun i => g.dyadic i.2) (gain_dyadic (graph F A e) a.dyadic)
  unfold Eligible
  rw [build_nodes F A a g hL e, full_relabel F A a g hL e]
  let f := (index F A a g e).symm
  refine ⟨le_max_right _ _, ⟨by
    change |(0 : ℚ)| ≤ _
    rw [abs_zero]
    positivity,
    fun v => hBounds.1 (f v), fun v => hBounds.2.2 (f v), fun v u => hBounds.2.1 (f v) (f u)⟩,
    fun v => Gap.augLevel_le (f v), Or.inl rfl, fun v => hdy.1 (f v),
    fun v => hdy.2.1 (f v), fun v u => hdy.2.2 (f v) (f u)⟩

end Networks.GapSelected
