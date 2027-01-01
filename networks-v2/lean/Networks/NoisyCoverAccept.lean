import Networks.NoisyCover
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

namespace Networks.NoisyCover

open Set MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- A seed can be fixed in the random coding ensemble before any channel observations. -/
noncomputable def uniformSeed : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniformSeed where
  measure_univ := by simp [uniformSeed, Real.volume_Icc]

private theorem uniformSeed_Iio {r : ℝ} (hr : r ≤ 1) :
    uniformSeed (Iio r) = ENNReal.ofReal r := by
  have hset : Iio r ∩ Icc (0 : ℝ) 1 = Ico 0 r := by
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.le.trans hr⟩
  rw [uniformSeed, Measure.restrict_apply measurableSet_Iio, hset, Real.volume_Ico, sub_zero]

/-- The local relay tests a proposal with a seed and an observation-dependent threshold. -/
noncomputable def thresholdMark (acceptance : α → ℝ≥0∞) (pair : α × ℝ) : α × Bool :=
  (pair.1, if pair.2 < (acceptance pair.1).toReal then true else false)

theorem measurable_thresholdMark {acceptance : α → ℝ≥0∞} (ha : Measurable acceptance) :
    Measurable (thresholdMark acceptance) :=
  measurable_fst.prodMk
    (measurable_const.ite (measurableSet_lt measurable_snd
      (ha.comp measurable_fst).ennreal_toReal) measurable_const)

/-- A proposal and its independent seed generate exactly the accepted submeasure. -/
theorem thresholdMark_apply_true (proposal : Measure α)
    {acceptance : α → ℝ≥0∞} (ha : Measurable acceptance) (haBound : ∀ x, acceptance x ≤ 1)
    {s : Set α} (hs : MeasurableSet s) :
    ((proposal.prod uniformSeed).map (thresholdMark acceptance)) (s ×ˢ {true}) =
      (proposal.withDensity acceptance) s := by
  have hmeas : MeasurableSet (s ×ˢ ({true} : Set Bool)) := hs.prod (measurableSet_singleton _)
  rw [Measure.map_apply (measurable_thresholdMark ha) hmeas,
    Measure.prod_apply ((measurable_thresholdMark ha) hmeas),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  have hfinite : acceptance x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (haBound x)
  have hone : (acceptance x).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (haBound x)
  by_cases hx : x ∈ s
  · have hsx : Prod.mk x ⁻¹' (thresholdMark acceptance ⁻¹' (s ×ˢ {true})) =
        Iio (acceptance x).toReal := by
      ext u
      simp [thresholdMark, hx]
    rw [hsx, uniformSeed_Iio hone, ENNReal.ofReal_toReal hfinite, indicator_of_mem hx]
  · have hsx : Prod.mk x ⁻¹' (thresholdMark acceptance ⁻¹' (s ×ˢ {true})) = ∅ := by
      ext u
      simp [thresholdMark, hx]
    simp [hsx, hx]

/-- Scale the desired density on the part below the clipping threshold. -/
noncomputable def clippedAcceptance (density : α → ℝ≥0∞) (threshold : ℝ≥0∞) : α → ℝ≥0∞ :=
  {x | density x ≤ threshold}.indicator (fun x => threshold⁻¹ * density x)

theorem measurable_clippedAcceptance {d : α → ℝ≥0∞} (hd : Measurable d) (threshold : ℝ≥0∞) :
    Measurable (clippedAcceptance d threshold) :=
  (measurable_const.mul hd).indicator (measurableSet_le hd measurable_const)

omit [MeasurableSpace α] in
theorem clippedAcceptance_le_one (d : α → ℝ≥0∞) {threshold : ℝ≥0∞}
    (hzero : threshold ≠ 0) (hfinite : threshold ≠ ∞) (x : α) :
    clippedAcceptance d threshold x ≤ 1 := by
  by_cases hx : d x ≤ threshold
  · rw [clippedAcceptance, indicator_of_mem hx]
    calc
      threshold⁻¹ * d x ≤ threshold⁻¹ * threshold := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel hzero hfinite
  · rw [clippedAcceptance, indicator_of_notMem hx]
    exact zero_le

/-- The first-acceptance law uses the test channel restricted to the likelihood threshold. -/
theorem withDensity_clippedAcceptance (proposal : Measure α) {d : α → ℝ≥0∞}
    (hd : Measurable d) (threshold : ℝ≥0∞) :
    proposal.withDensity (clippedAcceptance d threshold) =
      threshold⁻¹ • (proposal.withDensity d).restrict {x | d x ≤ threshold} := by
  have hset : MeasurableSet {x | d x ≤ threshold} := measurableSet_le hd measurable_const
  rw [clippedAcceptance, withDensity_indicator hset]
  change (proposal.restrict _).withDensity (threshold⁻¹ • d) = _
  rw [withDensity_smul _ hd, ← restrict_withDensity hset]

/-- Randomized acceptance at a fixed realization of the encoder's local observation. -/
noncomputable def clippedRow (proposal : Measure α) (d : α → ℝ≥0∞) (threshold : ℝ≥0∞) :
    Measure (α × Bool) :=
  (proposal.prod uniformSeed).map (thresholdMark (clippedAcceptance d threshold))

instance (proposal : Measure α) [IsProbabilityMeasure proposal] (d : α → ℝ≥0∞)
    (threshold : ℝ≥0∞) : IsProbabilityMeasure (clippedRow proposal d threshold) := by
  unfold clippedRow
  infer_instance

theorem clippedRow_true (proposal : Measure α) {d : α → ℝ≥0∞} (hd : Measurable d)
    {threshold : ℝ≥0∞} (hzero : threshold ≠ 0) (hfinite : threshold ≠ ∞)
    {s : Set α} (hs : MeasurableSet s) :
    clippedRow proposal d threshold (s ×ˢ {true}) =
      threshold⁻¹ * (proposal.withDensity d) (s ∩ {x | d x ≤ threshold}) := by
  rw [clippedRow, thresholdMark_apply_true proposal (measurable_clippedAcceptance hd threshold)
    (clippedAcceptance_le_one d hzero hfinite) hs, withDensity_clippedAcceptance proposal hd,
    smul_apply, smul_eq_mul, Measure.restrict_apply hs]

/-- The accepted log-likelihood clipping loss and all-rejected probability bound the
extra probability of a test failure on a finite compression table. -/
theorem clippedCover_error_bound (proposal : Measure α) [IsProbabilityMeasure proposal]
    {d : α → ℝ≥0∞} (hd : Measurable d) [IsProbabilityMeasure (proposal.withDensity d)]
    {threshold : ℝ≥0∞} (hzero : threshold ≠ 0) (hfinite : threshold ≠ ∞)
    (n : ℕ) {s : Set α} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin n => clippedRow proposal d threshold)
      ({book | firstAccepted (fun j => (book j).2) = none} ∪
        {book | ∃ i, firstAccepted (fun j => (book j).2) = some i ∧ (book i).1 ∈ s}) ≤
    (proposal.withDensity d) s + (proposal.withDensity d) {x | threshold < d x} +
      (1 - threshold⁻¹ * (proposal.withDensity d) {x | d x ≤ threshold}) ^ n := by
  let row := clippedRow proposal d threshold
  have hg : MeasurableSet {x | d x ≤ threshold} := measurableSet_le hd measurable_const
  change (Measure.pi fun _ : Fin n => row) (_ ∪ _) ≤ _
  refine (measure_union_le _ _).trans ?_
  rw [firstAccepted_none_measure, rejected_mass_eq, clippedRow_true proposal hd hzero hfinite
    MeasurableSet.univ, univ_inter]
  rw [add_comm ((1 - threshold⁻¹ * (proposal.withDensity d) {x | d x ≤ threshold}) ^ n)]
  have h := firstAccepted_success_upper row n hg threshold⁻¹
    (fun s hs => clippedRow_true proposal hd hzero hfinite hs) hs
  have hcomp : {x | d x ≤ threshold}ᶜ = {x | threshold < d x} := by
    ext x
    simp
  rw [hcomp] at h
  exact add_le_add h le_rfl

/-- The marks used above are realized by a finite table of independent proposal/seed pairs. -/
theorem clippedBook_map (proposal : Measure α) [IsProbabilityMeasure proposal]
    {d : α → ℝ≥0∞} (hd : Measurable d) (threshold : ℝ≥0∞) (n : ℕ) :
    (Measure.pi fun _ : Fin n => proposal.prod uniformSeed).map
      (fun book j => thresholdMark (clippedAcceptance d threshold) (book j)) =
    Measure.pi (fun _ : Fin n => clippedRow proposal d threshold) := by
  exact Measure.pi_map_pi
    (fun _ => (measurable_thresholdMark (measurable_clippedAcceptance hd threshold)).aemeasurable)

end Networks.NoisyCover
