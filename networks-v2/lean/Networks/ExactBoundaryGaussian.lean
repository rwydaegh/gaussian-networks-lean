import Networks.RelayPower
import Networks.RelayFresh

/-! Gaussian marginal rates at a physical cut with independent padding. -/

noncomputable section

namespace Networks.Exact.Phys

open Letters.Channel Letters.ScoreTest Letters.Smoothed Letters.OutputDivergence
  MeasureTheory ProbabilityTheory
  InformationTheory RelayChannel
open scoped ENNReal Classical

section Padding

variable {Ω A B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L : Ω → A} {Y : Ω → B} {Z : Ω → C}

/-- Independent local noise may be carried with an observation. -/
theorem boundary_info_padding
    (hL : Measurable L) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : IndepFun (fun w => (L w, Y w)) Z μ) :
    info μ L (fun w => (Y w, Z w)) = info μ L Y := by
  refine le_antisymm ?_ ?_
  · exact info_noise hL hY hZ hind measurable_id
  · exact info_noise hL (hY.prodMk hZ) measurable_const (indepFun_const_right _ ())
      (w := fun z => z.1.1) measurable_fst.fst

end Padding

variable {ι : Type} [Fintype ι] {n : ℕ} (N : RelayChannel ι) (c : RelayCode ι n)
  {S B : Set ι} {v : ι}

/-- Removing the receiver noise gives a signal determined by the upstream sample. -/
theorem noiseCut_input_factor (cut : N.Cut S B) (hv : v ∈ B) :
    (fun w : c.Base => N.observed c v w - w.2 v) = N.observed c v ∘ upstream c S := by
  have hvS : v ∉ S := fun h => Set.disjoint_left.mp cut.disjoint h hv
  funext w
  have ht (i : ι) (hi : i ∈ S) :
      N.transmit c i (upstream c S w) = N.transmit c i w :=
    N.transmit_congr c S (fun x y hx hy => cut.parents x y (Or.inl hx) hy)
      (upstream c S w) w rfl (fun x hx => by simp [upstream, mask, hx]) i hi
  simp only [Function.comp_apply, RelayChannel.observed, add_sub_cancel_right]
  have hsum : (∑ i, (N.gain v i : ℝ) • N.transmit c i (upstream c S w)) =
      ∑ i, (N.gain v i : ℝ) • N.transmit c i w := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : N.gain v i = 0
    · simp [hz]
    rw [ht i (cut.parents v i (Or.inr hv) hz)]
  rw [hsum]
  simp [upstream, mask, hvS]

/-- The information at one cut receiver, with the physical noise entropy as reference. -/
theorem noiseCut_info_at (cut : N.Cut S B) (hv : v ∈ B) {X : c.Base → Space n}
    (hobs : ∀ w, N.observed c v w = X w + w.2 v)
    (hX : Integrable (fun w => ‖X w‖ ^ 2) c.baseLaw) :
    info c.baseLaw (upstream c S) (N.observed c v) ≠ ∞ ∧
      (info c.baseLaw (upstream c S) (N.observed c v)).toReal = entropy c.baseLaw X - noise n := by
  let Z : c.Base → Space n := fun w => w.2 v
  let L := upstream c S
  have hL : Measurable L := measurable_upstream c S
  have hZ : Measurable Z := (measurable_pi_apply v).comp measurable_snd
  have hz : c.baseLaw.map Z = stdGaussian (Space n) :=
    ((measurePreserving_eval _ v).comp measurePreserving_snd).map_eq
  have hx : X = N.observed c v ∘ L := by
    rw [← noiseCut_input_factor N c cut hv]
    funext w
    rw [hobs, add_sub_cancel_right]
  have hm : Measurable X := hx.symm ▸ (N.measurable_observed c v).comp hL
  have hind : IndepFun L Z c.baseLaw := by
    have hd : Disjoint S {v} := Set.disjoint_left.mpr fun x h hx =>
      Set.disjoint_left.mp cut.disjoint h (by simpa using hx ▸ hv)
    simpa [L, Z, mask, Function.comp_def] using
      (upstream_indep c hd).comp measurable_id (measurable_pi_apply v)
  have hind' : IndepFun (fun w => (L w, X w)) Z c.baseLaw := by
    rw [hx]
    exact hind.comp (measurable_id.prodMk (N.measurable_observed c v)) measurable_id
  rw [show N.observed c v = fun w => X w + Z w from funext hobs]
  exact Parity.info_gaussian hL hm hZ (N.measurable_observed c v) hz hx hind' hX

/-- Attaching any tuple of fresh noise coordinates leaves a cut marginal unchanged. -/
theorem noiseCut_info_pad (cut : N.Cut S B) (hv : v ∈ B) {T : Set ι} (hT : Disjoint (S ∪ {v}) T)
    {C : Type} [MeasurableSpace C] {pad : (ι → Space n) → C} (hpad : Measurable pad) :
    info c.baseLaw (upstream c S) (fun w => (N.observed c v w, pad (mask T w.2))) =
      info c.baseLaw (upstream c S) (N.observed c v) := by
  have h := (upstream_indep c hT).comp
    ((measurable_upstream c S).prodMk (N.measurable_observed c v)) hpad
  have huu : upstream c S ∘ upstream c (S ∪ {v}) = upstream c S := by
    funext w
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i ∈ S <;> simp [upstream, mask, hi]
  have hobs := N.observed_on_upstream c cut v hv (S := S ∪ {v})
    Set.subset_union_left (by simp)
  change IndepFun (fun w => ((upstream c S ∘ upstream c (S ∪ {v})) w,
    N.observed c v (upstream c (S ∪ {v}) w))) _ _ at h
  rw [huu] at h
  simp only [hobs] at h
  exact boundary_info_padding (measurable_upstream c S) (N.measurable_observed c v)
    (hpad.comp ((measurable_mask T).comp measurable_snd)) h

/-- Constant padding is useful for single-word physical boundary observations. -/
theorem noiseCut_info_const {C : Type} [MeasurableSpace C] (z : C) :
    info c.baseLaw (upstream c S) (fun w => (N.observed c v w, z)) =
      info c.baseLaw (upstream c S) (N.observed c v) :=
  boundary_info_padding (measurable_upstream c S) (N.measurable_observed c v)
    measurable_const (indepFun_const_right _ _)

end Networks.Exact.Phys
