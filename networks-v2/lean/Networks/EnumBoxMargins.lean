import Networks.EnumBoxSeparate
import Networks.EnumCompact
import Networks.EnumPaths

/-!
Margins for a finite set of relay histories and for the final decoding step.
The required precision at a time can depend on rounding choices at later times.
-/

noncomputable section

namespace Networks.Enum

open Letters.Channel

variable {ι : Type} [Fintype ι] {n : ℕ} {H : FullRelayChannel ι}
    {c : RelayCode ι n} [TopologicalSpace c.M] {K : Set c.Sample}

theorem GoodCompact.relay_margin (h : GoodCompact H c K) (i : ι) (t : Fin n) (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ K, ∀ y ∈ K,
        q k (H.toRelayChannel.transmit c i x.1 t) ≠ q k (H.toRelayChannel.transmit c i y.1 t) →
        ∃ s < t, r < |H.toRelayChannel.observed c i x.1 s -
          H.toRelayChannel.observed c i y.1 s| := by
  let z (x : c.Sample) (s : {s : Fin n // s < t}) := H.toRelayChannel.observed c i x.1 s.val
  have hz (s) : ContinuousOn (fun x => z x s) K :=
    (EuclideanSpace.proj s.val : Space n →L[ℝ] ℝ).continuous.comp_continuousOn (h.observed i)
  have he (x : c.Sample) (_ : x ∈ K) (y : c.Sample) (_ : y ∈ K)
      (hs : ∀ s, z x s = z y s) :
      qIndex k (H.toRelayChannel.transmit c i x.1 t) =
       qIndex k (H.toRelayChannel.transmit c i y.1 t) := by
    rw [H.toRelayChannel.transmit_eq, H.toRelayChannel.transmit_eq]
    exact congrArg (qIndex k) (c.strict i t _ _ fun s hs' => hs ⟨s, hs'⟩)
  obtain ⟨r, hr, hsep⟩ := compact_separate h.compact _ (h.relayIndex i t k) z hz he
  refine ⟨r, hr, ?_⟩
  intro x hx y hy hne
  obtain ⟨s, hs⟩ := hsep x hx y hy (fun he' => hne (by simp only [q, he']))
  exact ⟨s.val, s.property, hs⟩

theorem GoodCompact.sink_margin [DiscreteTopology c.M] (h : GoodCompact H c K) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∀ y ∈ K, x.1.1 ≠ y.1.1 →
        ∃ s, δ < |H.received c x s - H.received c y s| := by
  refine compact_separate h.compact (fun w : c.Sample => w.1.1)
    (continuous_fst.comp continuous_fst).continuousOn
    (fun w s => H.received c w s) (fun s =>
      (EuclideanSpace.proj s : Space n →L[ℝ] ℝ).continuous.comp_continuousOn h.received) ?_
  intro x hx y hy he
  rw [← h.success x hx, ← h.success y hy]
  exact congrArg c.decode (by ext s; exact he s)

/-- One common tolerance at a given time and rounding level suffices at all
relays, including when there are no relays. -/
theorem GoodCompact.margins [DiscreteTopology c.M] (h : GoodCompact H c K) :
    ∃ (d : Fin n → ℕ → ℝ) (δ : ℝ), (∀ t k, 0 < d t k) ∧ 0 < δ ∧
      (∀ t k i, ∀ x ∈ K, ∀ y ∈ K,
        q k (H.toRelayChannel.transmit c i x.1 t) ≠ q k (H.toRelayChannel.transmit c i y.1 t) →
        ∃ s < t, d t k < |H.toRelayChannel.observed c i x.1 s -
          H.toRelayChannel.observed c i y.1 s|) ∧
      (∀ x ∈ K, ∀ y ∈ K, x.1.1 ≠ y.1.1 →
        ∃ s, δ < |H.received c x s - H.received c y s|) := by
  choose r hr hsep using h.relay_margin
  choose d hd dle using
    fun t k => finite_margin (fun i => r i t k) (fun i => hr i t k)
  obtain ⟨δ, hδ, hsink⟩ := h.sink_margin
  refine ⟨d, δ, hd, hδ, ?_, hsink⟩
  intro t k i x hx y hy hne
  obtain ⟨s, hs, hlt⟩ := hsep i t k x hx y hy hne
  exact ⟨s, hs, (dle t k i).trans_lt hlt⟩

/-- The gap between clean observations survives rounding the signals and
extending the two noise representatives to their entire grid boxes. -/
theorem sep_of_margin {p p' : Path ι n} {i : Option ι} {t : Fin n} {r x y z z' : ℝ}
    (hgap : r < |x - y|)
    (hmem : z ∈ Set.Ico (p.lo i t : ℝ) (p.hi i t : ℝ))
    (hmem' : z' ∈ Set.Ico (p'.lo i t : ℝ) (p'.hi i t : ℝ))
    (hw : (p.hi i t : ℝ) - p.lo i t ≤ r / 4)
    (hw' : (p'.hi i t : ℝ) - p'.lo i t ≤ r / 4)
    (he : |(mean H p i t : ℝ) + z - x| ≤ r / 4)
    (he' : |(mean H p' i t : ℝ) + z' - y| ≤ r / 4) :
    Sep H p p' i t := by
  obtain ⟨hl, hu⟩ := hmem
  obtain ⟨hl', hu'⟩ := hmem'
  obtain ⟨ha, hb⟩ := abs_le.mp he
  obtain ⟨ha', hb'⟩ := abs_le.mp he'
  rcases lt_abs.mp hgap with h | h
  · right
    have hu : (mean H p' i t : ℝ) + p'.hi i t ≤ (mean H p i t : ℝ) + p.lo i t :=
      by linarith only [h, ha, hb', hl', hu, hw, hw']
    exact_mod_cast hu
  · left
    have hu : (mean H p i t : ℝ) + p.hi i t ≤ (mean H p' i t : ℝ) + p'.lo i t :=
      by linarith only [h, hb, ha', hl, hu', hw, hw']
    exact_mod_cast hu

end Networks.Enum
