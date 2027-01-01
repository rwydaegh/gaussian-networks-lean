import Networks.NoisyTrajectoryLimit

/-! The comparison holds uniformly in the message, message alphabet and
measurable event, even when the event tests a joint property of all blocks. -/

noncomputable section

namespace Networks.NoisyTrajectory

open MeasureTheory NoisyCode NoisyPacking NoisyCover Filter
open scoped ENNReal NNReal Topology

private theorem abs_sub_lt_of_event_le {W Y : Type*} [MeasurableSpace W] [MeasurableSpace Y]
    {μ : Measure W} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : W → Y} (hf : Measurable f) {c : ℝ≥0∞} {ε : ℝ} (hc : c < ENNReal.ofReal ε)
    (h : ∀ A : Set Y, MeasurableSet A → μ (f ⁻¹' A) ≤ ν A + c)
    {A : Set Y} (hA : MeasurableSet A) :
    |μ.real (f ⁻¹' A) - ν.real A| < ε := by
  have hc' : c ≠ ∞ := ne_top_of_lt hc
  have hε : c.toReal < ε := by
    have he := (ENNReal.ofReal_pos.mp (bot_le.trans_lt hc)).le
    simpa only [ENNReal.toReal_ofReal he] using
      (ENNReal.toReal_lt_toReal hc' ENNReal.ofReal_ne_top).mpr hc
  have hl (s : Set Y) (hs : MeasurableSet s) : μ.real (f ⁻¹' s) ≤ ν.real s + c.toReal := by
    have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hc'⟩) (h s hs)
    rw [ENNReal.toReal_add (measure_ne_top _ _) hc'] at hu
    exact hu
  have hn := hl Aᶜ hA.compl
  rw [Set.preimage_compl, probReal_compl_eq_one_sub (hf hA), probReal_compl_eq_one_sub hA] at hn
  rw [abs_lt]
  constructor <;> linarith [hl A hA]

variable {ι : Type} [Fintype ι]

/-- Uniform convergence in total variation of the decoder data on the
actual path to the product of ideal Gaussian test-channel blocks. -/
theorem totalVariation (H : FullRelayChannel ι) (b : ℕ) (t r : ι → ℝ)
    (ht : ∀ i, Real.log (proposalVariance H i : ℝ) / 2 < t i) (htr : ∀ i, t i < r i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : Rule ι b n),
      (∀ j i, T.mark j i = rejectionMark (density := fun _ => density (proposalVariance H) n)
        (fun _ => clip n t) j i) →
      ∀ (m : ℕ) (a : Fin (m+1)) (A : Set (Fin (b+1) → ScoreInput ι n)), MeasurableSet A →
        |(sampleLaw (fun i => labelMax n (r i)) b m (standard n) (proposal (proposalVariance H) n)).real
          (trueInput H T a ⁻¹' A) -
          (Measure.pi (fun _ : Fin (b+1) => gaussianTarget H n)).real A| < ε := by
  have hc := ENNReal.Tendsto.const_mul (a := (↑(b+1 : ℕ) : ℝ≥0∞))
    (gaussianError_tendsto H t r ht htr) (Or.inr (by finiteness))
  rw [mul_zero] at hc
  filter_upwards [hc.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with n hn
  intro T hm m a A hA
  exact abs_sub_lt_of_event_le (measurable_trueInput H T a
    (measurable_density (proposalVariance H) n) hm) hn
    (fun _ hs => gaussian_le H T a (proposalVariance_ne_zero H)
      (clip_ge_one n t (nonneg_clip_rate H t ht)) (fun _ => ENNReal.ofReal_ne_top) hm hs) hA

end Networks.NoisyTrajectory
