import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
Projecting a compact portion of a measurable graph gives a compact set of continuity.
The graph law allows a single approximation for a countable family of functions.
-/

noncomputable section
namespace Networks.Enum

open MeasureTheory TopologicalSpace Set
open scoped ENNReal

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]

theorem continuousOn_of_compact_graph {f : X → Y} {C : Set (X × Y)}
    (hc : IsCompact C) (hg : ∀ p ∈ C, f p.1 = p.2) :
    ContinuousOn f (Prod.fst '' C) := by
  apply continuousOn_iff_isClosed.mpr
  intro t ht
  refine ⟨Prod.fst '' (C ∩ Prod.snd ⁻¹' t),
    ((hc.inter_right (ht.preimage continuous_snd)).image continuous_fst).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    exact ⟨⟨p, ⟨hp, show p.2 ∈ t from hg p hp ▸ (show f p.1 ∈ t from hx)⟩, rfl⟩,
      ⟨p, hp, rfl⟩⟩
  · rintro ⟨⟨p, ⟨hp, ht'⟩, rfl⟩, hx⟩
    exact ⟨show f p.1 ∈ t from (hg p hp).symm ▸ (show p.2 ∈ t from ht'), hx⟩

variable [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [PolishSpace X] [PolishSpace Y]

theorem compact_continuity {μ : Measure X} [IsFiniteMeasure μ] {s : Set X}
    (hs : MeasurableSet s) {f : X → Y} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, K ⊆ s ∧ IsCompact K ∧ ContinuousOn f K ∧ μ.real s - ε ≤ μ.real K := by
  let G : X → X × Y := fun x => (x, f x)
  have hG : Measurable G := measurable_id.prodMk hf
  let A : Set (X × Y) := {p | p.1 ∈ s ∧ f p.1 = p.2}
  have hA : MeasurableSet A :=
    (measurable_fst hs).inter (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
  obtain ⟨C, hCA, hc, hC⟩ := hA.exists_isCompact_lt_add (measure_ne_top (μ.map G) A)
    (ENNReal.ofReal_pos.mpr hε).ne'
  let K := Prod.fst '' C
  have hK : IsCompact K := hc.image continuous_fst
  refine ⟨K, ?_, hK, continuousOn_of_compact_graph hc (fun p hp => (hCA hp).2), ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hCA hp).1
  have hA' : G ⁻¹' A = s := by ext x; simp [A, G]
  have hC' : G ⁻¹' C = K := by
    ext x
    constructor
    · exact fun h => ⟨G x, h, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      change (p.1, f p.1) ∈ C
      rw [(hCA hp).2]
      exact hp
  rw [Measure.map_apply hG hA, Measure.map_apply hG hc.measurableSet, hA', hC'] at hC
  have hR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ K, ENNReal.ofReal_ne_top⟩) hC.le
  rw [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at hR
  exact sub_le_iff_le_add.mpr hR

end Networks.Enum
