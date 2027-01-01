import Networks.NoisyTrajectory
import Networks.NoisyCoverTail

/-! A default label gives a total deterministic selection function.
We charge every all-rejected book to the covering error, including books
for which the default label would itself have passed the decoding test. -/

noncomputable section

namespace Networks.NoisyTrajectory

open MeasureTheory Set NoisyCover
open scoped ENNReal Classical

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {k : ℕ}

def chosen (fallback : Fin k) (book : Fin k → X × Bool) : X :=
  (book ((firstAccepted (fun j => (book j).2)).getD fallback)).1

theorem measurable_chosen (fallback : Fin k) :
    Measurable (chosen (X := X) fallback) := by
  intro s hs
  have he : chosen fallback ⁻¹' s =
      ⋃ r : Option (Fin k), {b : Fin k → X × Bool | firstAccepted (fun j => (b j).2) = r} ∩
        {b | (b (r.getD fallback)).1 ∈ s} := by
    ext b
    simp [chosen]
  rw [he]
  refine MeasurableSet.iUnion fun r => MeasurableSet.inter ?_ ?_
  · exact measurableSet_firstAccepted_eq
      (accept := fun (b : Fin k → X × Bool) j => (b j).2)
      (fun j => measurable_snd.comp (measurable_pi_apply j)) r
  · exact (measurable_fst.comp (measurable_pi_apply _)) hs

/-- The selected reproduction of a seeded compression book. -/
def selected (fallback : Fin k) (d : X → ℝ≥0∞) (c : ℝ≥0∞)
    (book : Fin k → X × ℝ) : X :=
  chosen fallback fun j => thresholdMark (clippedAcceptance d c) (book j)

theorem measurable_selected (fallback : Fin k) {d : W → X → ℝ≥0∞}
    (hd : Measurable (Function.uncurry d)) (c : ℝ≥0∞) :
    Measurable (fun z : W × (Fin k → X × ℝ) => selected fallback (d z.1) c z.2) := by
  refine (measurable_chosen fallback).comp (Measurable.of_eval fun j => ?_)
  have hp : Measurable (fun z : W × (Fin k → X × ℝ) => z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact (measurable_fst.comp hp).prodMk (measurable_const.ite
    (measurableSet_lt (measurable_snd.comp hp)
      ((measurable_clippedAcceptance hd c).comp
        (measurable_fst.prodMk (measurable_fst.comp hp))).ennreal_toReal) measurable_const)

def missBound (k : ℕ) (c : ℝ≥0∞) :=
  ENNReal.ofReal (Real.exp (-(k : ℝ) * (c⁻¹).toReal / 2))

theorem selected_le (proposal : Measure X) [IsProbabilityMeasure proposal]
    (fallback : Fin k) {d : X → ℝ≥0∞} (hd : Measurable d)
    [IsProbabilityMeasure (proposal.withDensity d)]
    {c : ℝ≥0∞} (hc : 1 ≤ c) (hfinite : c ≠ ∞)
    {s : Set X} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin k => proposal.prod uniformSeed) (selected fallback d c ⁻¹' s) ≤
      (proposal.withDensity d) s + (3 * (proposal.withDensity d) {x | c < d x} + missBound k c) := by
  let T := proposal.withDensity d
  let F (b : Fin k → X × ℝ) (j : Fin k) := thresholdMark (clippedAcceptance d c) (b j)
  have hF : Measurable F := Measurable.of_eval fun j =>
    (measurable_thresholdMark (measurable_clippedAcceptance hd c)).comp (measurable_pi_apply j)
  let G := {x | d x ≤ c}
  have hg : MeasurableSet G := measurableSet_le hd measurable_const
  have hzero : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
  change (Measure.pi fun _ : Fin k => proposal.prod uniformSeed)
    (F ⁻¹' (chosen fallback ⁻¹' s)) ≤ _
  rw [← Measure.map_apply hF (measurable_chosen _ hs)]
  unfold F
  rw [clippedBook_map proposal hd c k]
  refine (measure_mono ?_).trans ((clippedCover_error_bound proposal hd hzero hfinite k hs).trans ?_)
  · intro b hb
    change (b ((firstAccepted fun j => (b j).2).getD fallback)).1 ∈ s at hb
    cases h : firstAccepted (fun j => (b j).2) with
    | none => exact Or.inl h
    | some i =>
      rw [h] at hb
      exact Or.inr ⟨i, h, hb⟩
  · have hinv : c⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hc
    have hr := rejection_pow_le_tail_add_exp (show T G ≤ 1 from prob_le_one) hinv k
    have hcomp : 1 - T G = T {x | c < d x} := by
      have he : {x | c < d x} = Gᶜ := by ext x; simp [G]
      rw [he, measure_compl hg (measure_ne_top _ _), measure_univ]
    rw [hcomp] at hr
    refine (add_le_add le_rfl hr).trans_eq ?_
    change T s + T {x | c < d x} + (2 * T {x | c < d x} + missBound k c) =
      T s + (3 * T {x | c < d x} + missBound k c)
    ring

section Relays

variable {ι Z : Type*} [Fintype ι] [MeasurableSpace Z]
    (μ : Measure W) [IsProbabilityMeasure μ] (Q : ι → Measure X) [∀ i, IsProbabilityMeasure (Q i)]
    (R : ι → Measure Z) [∀ i, IsProbabilityMeasure (R i)]
    {L : ι → ℕ} (a : ∀ i, Fin (L i))
    (d : ι → W → X → ℝ≥0∞) (c : ι → ℝ≥0∞) (g : ι → W → Z → X)

/-- Each proposal is paired with an independent uniform mark. -/
def proposals (L : ι → ℕ) (Q : ι → Measure X) :=
  Measure.pi (fun i => Measure.pi fun _ : Fin (L i) => (Q i).prod uniformSeed)

def actual (p : W × (∀ i, Fin (L i) → X × ℝ)) : W × (ι → X) :=
  (p.1, fun i => selected (a i) (d i p.1) (c i) (p.2 i))

def ideal (p : W × (ι → Z)) : W × (ι → X) :=
  (p.1, fun i => g i p.1 (p.2 i))

def coverError (L : ι → ℕ) : ℝ≥0∞ :=
  ∑ i, (3 * (μ.prod (R i)) {p | c i < d i p.1 (g i p.1 p.2)} + missBound (L i) (c i))

omit [Fintype ι] in
theorem measurable_actual (hd : ∀ i, Measurable (Function.uncurry (d i))) :
    Measurable (actual a d c) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_selected (a i) (hd i) (c i)).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

omit [Fintype ι] in
theorem measurable_ideal (hg : ∀ i, Measurable (Function.uncurry (g i))) :
    Measurable (ideal g) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    (hg i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

/-- Conditional on the common input and observation variables, the relay
tables are independent. Integrating their individual clipping tails gives
a bound for any joint test, including ones involving the destination. -/
theorem relays_le (hd : ∀ i, Measurable (Function.uncurry (d i)))
    (hc : ∀ i, 1 ≤ c i) (hf : ∀ i, c i ≠ ∞)
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hlaw : ∀ i, ∀ᵐ w ∂μ, (R i).map (g i w) = (Q i).withDensity (d i w))
    {A : Set (W × (ι → X))} (hA : MeasurableSet A) :
    (μ.prod (proposals L Q)) (actual a d c ⁻¹' A) ≤
      (μ.prod (Measure.pi R)) (ideal g ⁻¹' A) + coverError μ R d c g L := by
  let T (i : ι) := {p : W × Z | c i < d i p.1 (g i p.1 p.2)}
  have ht (i : ι) : MeasurableSet (T i) := measurableSet_lt measurable_const
    ((hd i).comp (measurable_fst.prodMk (hg i)))
  let e (i : ι) (w : W) := 3 * R i (Prod.mk w ⁻¹' T i) + missBound (L i) (c i)
  have he (i : ι) : Measurable (e i) :=
    ((measurable_measure_prodMk_left (ht i)).const_mul _).add measurable_const
  have heq : coverError μ R d c g L = ∫⁻ w, ∑ i, e i w ∂μ := by
    rw [lintegral_finsetSum _ (fun i _ => he i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold e
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (measurable_measure_prodMk_left (ht i)), ← Measure.prod_apply (ht i)]
  have him := measurable_ideal g hg hA
  unfold proposals
  rw [Measure.prod_apply (measurable_actual a d c hd hA), Measure.prod_apply him, heq,
    ← lintegral_add_left (measurable_measure_prodMk_left him)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_iff.mpr hlaw] with w hw
  have hg' (i : ι) : Measurable (g i w) := (hg i).comp measurable_prodMk_left
  let V (i : ι) := (R i).map (g i w)
  have hV (i : ι) : IsProbabilityMeasure (V i) := by
    constructor
    unfold V
    rw [Measure.map_apply (hg' i) MeasurableSet.univ, preimage_univ, measure_univ]
  have hv : MeasurePreserving (fun z : ι → Z => fun i => g i w (z i))
      (Measure.pi R) (Measure.pi V) :=
    measurePreserving_pi R V fun i => ⟨hg' i, rfl⟩
  have hs : MeasurableSet (Prod.mk w ⁻¹' A) := measurable_prodMk_left hA
  have hr (i : ι) : Measurable (selected (a i) (d i w) (c i)) :=
    (measurable_selected (a i) (hd i) (c i)).comp measurable_prodMk_left
  change _ ≤ Measure.pi R ((fun z i => g i w (z i)) ⁻¹' (Prod.mk w ⁻¹' A)) + _
  rw [hv.measure_preimage hs.nullMeasurableSet]
  refine simultaneous_le (fun i => Measure.pi fun _ : Fin (L i) => (Q i).prod uniformSeed)
    V (fun i => selected (a i) (d i w) (c i)) hr (fun i => e i w) ?_ hs
  intro i s hms
  have hd' : Measurable (d i w) := (hd i).comp measurable_prodMk_left
  have : IsProbabilityMeasure ((Q i).withDensity (d i w)) := by rw [← hw i]; exact hV i
  have hm : MeasurableSet {x | c i < d i w x} := measurableSet_lt measurable_const hd'
  have he' : R i (Prod.mk w ⁻¹' T i) = (Q i).withDensity (d i w) {x | c i < d i w x} := by
    rw [← hw i, Measure.map_apply (hg' i) hm]
    rfl
  unfold V e
  rw [he', hw i]
  exact selected_le (Q i) (a i) hd' (hc i) (hf i) hms

end Relays

end Networks.NoisyTrajectory
