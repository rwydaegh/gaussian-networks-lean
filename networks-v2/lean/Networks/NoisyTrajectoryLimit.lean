import Networks.NoisyTrajectoryRule
import Networks.NoisyCoverNetwork

/-! The operating rates leave a strict gap on each side of the clipping
threshold. Consequently both the trajectory error and the missed-test
probability go to zero at every fixed number of blocks. -/

noncomputable section

namespace Networks.NoisyTrajectory

open Letters.Channel MeasureTheory NoisyCode NoisyPacking NoisyCover Filter
open scoped ENNReal NNReal Classical Topology

variable {ι : Type} [Fintype ι] (H : FullRelayChannel ι) (b : ℕ) (t r : ι → ℝ)

def clipFailure (i : ι) (n : ℕ) :=
  ((rawLaw (ι := ι) (standard n)).prod (standard n))
    {z | clip n t i < localDensity H (density (proposalVariance H) n) i z.1 (test H i z.1 z.2)}

theorem density_eq (i : ι) {n : ℕ} (w : Description ι n) :
    localDensity H (density (proposalVariance H) n) i w.1 (test H i w.1 (w.2 i)) =
      ENNReal.ofReal (Real.exp (∑ j, relayCompressionScore H i (letter w j))) := by
  simp [localDensity, density, test, gaussianCompressionDensity, gaussianCompressionBlockDensity,
    relayCompressionScore, relayReproduction, relayObservation, relayMean, letter, rawCoord,
    observe, WithLp.ofLp_sum, Finset.sum_apply]

private theorem same_event {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    {f : X → Y} {g : X → Z} (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ ρ)
    {A : Set Y} {B : Set Z} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (he : ∀ x, f x ∈ A ↔ g x ∈ B) : ν A = ρ B := by
  rw [← hf.measure_preimage ha.nullMeasurableSet, ← hg.measure_preimage hb.nullMeasurableSet]
  exact congrArg μ (Set.ext he)

private theorem selector_law (i : ι) (n : ℕ) :
    MeasurePreserving (fun w : Description ι n => (w.1, w.2 i)) (blockLetterLaw ι n)
      ((rawLaw (ι := ι) (standard n)).prod (standard n)) :=
  (MeasurePreserving.id (rawLaw (ι := ι) (standard n))).prod
    (measurePreserving_eval (fun _ : ι => standard n) i)

private theorem measurable_den (i : ι) (n : ℕ) :
    Measurable (fun z : Raw ι n × Space n =>
      localDensity H (density (proposalVariance H) n) i z.1 (test H i z.1 z.2)) := by
  exact measurable_gaussianCompressionDensity (proposalVariance H i)
    ((measurable_observe (n := n) H i).comp measurable_fst) (measurable_test (n := n) H i)

private theorem measurable_score_exp (i : ι) (n : ℕ) :
    Measurable (fun w : Fin n → Letter ι =>
      ENNReal.ofReal (Real.exp (∑ j, relayCompressionScore H i (w j)))) :=
  (Finset.measurable_fun_sum Finset.univ fun j _ =>
    (measurable_relayCompressionScore H i).comp
      (measurable_pi_apply j)).exp.ennreal_ofReal

private theorem clipFailure_eq (i : ι) (n : ℕ) :
    (Measure.pi fun _ : Fin n => letterLaw ι)
      {w | clip n t i < ENNReal.ofReal (Real.exp (∑ j, relayCompressionScore H i (w j)))} =
      clipFailure H t i n := by
  have ha := measurableSet_lt (measurable_const (a := clip n t i)) (measurable_score_exp H i n)
  have hb := measurableSet_lt (measurable_const (a := clip n t i)) (measurable_den H i n)
  have he (w : Description ι n) :
      clip n t i < ENNReal.ofReal (Real.exp (∑ j, relayCompressionScore H i (letter w j))) ↔
      clip n t i < localDensity H (density (proposalVariance H) n) i w.1 (test H i w.1 (w.2 i)) := by
    rw [density_eq]
  exact same_event (measurePreserving_letter ι n) (selector_law i n) ha hb he

theorem clipFailure_tendsto (i : ι) (ht : Real.log (proposalVariance H i : ℝ) / 2 < t i) :
    Tendsto (clipFailure H t i) atTop (𝓝 0) := by
  have h := likelihood_tail_tendsto_zero (measurable_relayCompressionScore H i)
    (integrable_relayCompressionScore H i) ((integral_relayCompressionScore H i).trans_lt ht)
  exact h.congr' (Eventually.of_forall (clipFailure_eq H t i))

theorem nonneg_clip_rate
    (ht : ∀ i, Real.log (proposalVariance H i : ℝ) / 2 < t i) (i : ι) : 0 ≤ t i := by
  have h : (1 : ℝ≥0) ≤ proposalVariance H i :=
    le_trans (by norm_num : (1 : ℝ≥0) ≤ 2) (two_le_proposalVariance H i)
  exact (div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (by norm_num)).trans (ht i).le

theorem gaussianError_tendsto
    (ht : ∀ i, Real.log (proposalVariance H i : ℝ) / 2 < t i) (htr : ∀ i, t i < r i) :
    Tendsto (fun n => gaussianError H (proposalVariance H) (clip n t)
      (fun i => labelMax n (r i)) n) atTop (𝓝 0) := by
  have hi (i : ι) : Tendsto (fun n => 3 * clipFailure H t i n +
      missBound (labelMax n (r i) + 1) (clip n t i)) atTop (𝓝 0) := by
    have hr := (nonneg_clip_rate H t ht i).trans (htr i).le
    have hm := missBound_tendsto_zero (htr i) (fun n => labelMax n (r i) + 1)
      (fun n => by simpa only [Fintype.card_fin] using label_card_lower n hr)
    have h := ENNReal.Tendsto.const_mul (a := (3 : ℝ≥0∞))
      (clipFailure_tendsto H t i (ht i)) (Or.inr (by finiteness))
    rw [mul_zero] at h
    simpa only [add_zero, missBound, clip] using h.add hm
  have h := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hi i)
  rw [Finset.sum_const_zero] at h
  exact h

theorem error_tendsto
    (f : Finset ι → ScalarInput ι → ℝ) (hf : ∀ S, Measurable (f S)) (q : Finset ι → ℝ)
    (ht : ∀ i, Real.log (proposalVariance H i : ℝ) / 2 < t i) (htr : ∀ i, t i < r i)
    (hi : ∀ S, Integrable (f S ∘ scalarInput H) (letterLaw ι))
    (hq : ∀ S, q S < ∫ w, f S (scalarInput H w) ∂letterLaw ι) :
    Tendsto (error H b (proposalVariance H) t r f q) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a := (↑(b+1 : ℕ) : ℝ≥0∞))
    (badBlock_tendsto H f q b hf hi hq) (Or.inr (by finiteness))
  have h2 := ENNReal.Tendsto.const_mul (a := (↑(b+1 : ℕ) : ℝ≥0∞))
    (gaussianError_tendsto H t r ht htr) (Or.inr (by finiteness))
  have h := h1.add h2
  rw [mul_zero, add_zero] at h
  unfold error
  apply (ENNReal.tendsto_toReal_zero_iff
    (fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun _ => min_le_left _ _)

end Networks.NoisyTrajectory
