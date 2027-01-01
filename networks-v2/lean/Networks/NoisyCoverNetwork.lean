import Networks.NoisyCoverGaussian
import Networks.NoisyCoverLetter
import Mathlib.Probability.Independence.CharacteristicFunction

namespace Networks.NoisyCover

open Set MeasureTheory ProbabilityTheory NoisyTrajectory
open scoped BigOperators NNReal

variable {ι : Type} [Fintype ι] (H : FullRelayChannel ι)

private theorem hasLaw_std_eval (i : ι) :
    HasLaw (Function.eval i) (gaussianReal 0 1) (relayLaw ι) :=
  (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw

private theorem hasLaw_gaussian_sum (a : ι → ℝ) :
    HasLaw (fun x : ι → ℝ => ∑ j, a j * x j)
      (gaussianReal 0 (∑ j, (a j ^ 2).toNNReal)) (relayLaw ι) := by
  let F (i : ι) (x : ℝ) := a i * x
  have hF (i : ι) : Measurable (F i) := measurable_id.const_mul _
  have hm (i : ι) : AEMeasurable (fun x : ι → ℝ => F i (x i)) (relayLaw ι) :=
    ((hF i).comp (measurable_pi_apply i)).aemeasurable
  have hind := iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1)
    (X := F) (fun i => (hF i).aemeasurable)
  have hLaw (i : ι) : HasLaw (fun x : ι → ℝ => F i (x i))
      (gaussianReal 0 (a i ^ 2).toNNReal) (relayLaw ι) := by
    simpa [F, Real.toNNReal_of_nonneg (sq_nonneg _)] using gaussianReal_const_mul (hasLaw_std_eval i) (a i)
  refine ⟨(Finset.measurable_sum _ fun i _ => (hF i).comp (measurable_pi_apply i)).aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  change charFun ((relayLaw ι).map (fun x => ∑ i, F i (x i))) = _
  rw [hind.charFun_map_fun_sum_eq_prod hm]
  simp_rw [fun i => (hLaw i).map_eq]
  funext t
  simp only [Finset.prod_apply, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]

private theorem hasLaw_gaussian_add_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A → ℝ} {g : B → ℝ} (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ≥0} (hfl : HasLaw f (gaussianReal 0 a) μ) (hgl : HasLaw g (gaussianReal 0 b) ν) :
    HasLaw (fun w : A × B => f w.1 + g w.2) (gaussianReal 0 (a+b)) (μ.prod ν) := by
  have hi := indepFun_prod (μ := μ) (ν := ν) hf hg
  have hx := hfl.fun_comp (measurePreserving_fst (μ := μ) (ν := ν)).hasLaw
  have hy := hgl.fun_comp (measurePreserving_snd (μ := μ) (ν := ν)).hasLaw
  refine ⟨((hf.comp measurable_fst).add (hg.comp measurable_snd)).aemeasurable, ?_⟩
  change (μ.prod ν).map ((fun w : A × B => f w.1) + (fun w : A × B => g w.2)) = _
  simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun hi hx hy

theorem measurable_relayMean (i : ι) : Measurable (relayMean H i) := by
  unfold relayMean
  exact (measurable_snd.fst.const_mul _).add
    (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_snd.snd).const_mul _)

theorem measurable_relayObservation (i : ι) : Measurable (relayObservation H i) :=
  (measurable_relayMean H i).add ((measurable_pi_apply i).comp measurable_fst.fst)

theorem measurable_relayReproduction (i : ι) : Measurable (relayReproduction H i) :=
  ((measurable_relayObservation H i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)

private noncomputable def signalVariance (i : ι) : ℝ≥0 :=
  ((H.source i : ℝ)^2).toNNReal + ∑ j, ((H.gain i j : ℝ)^2).toNNReal

private theorem hasLaw_inputMean (i : ι) : HasLaw
    (fun x : ℝ × (ι → ℝ) => relayMean H i (0, x))
    (gaussianReal 0 (signalVariance H i)) ((gaussianReal 0 1).prod (relayLaw ι)) := by
  let f (z : ℝ) := (H.source i : ℝ) * z
  let g (x : ι → ℝ) := ∑ j, (H.gain i j : ℝ) * x j
  have hfm : Measurable f := measurable_id.const_mul _
  have hgm : Measurable g := Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _
  have hf : HasLaw f (gaussianReal 0 ((H.source i : ℝ)^2).toNNReal) (gaussianReal 0 1) := by
    have hid : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) := ⟨measurable_id.aemeasurable, by simp⟩
    simpa [f, Real.toNNReal_of_nonneg (sq_nonneg _)] using gaussianReal_const_mul hid (H.source i : ℝ)
  have hg : HasLaw g (gaussianReal 0 (∑ j, ((H.gain i j : ℝ)^2).toNNReal)) (relayLaw ι) :=
    hasLaw_gaussian_sum (fun j => (H.gain i j : ℝ))
  exact hasLaw_gaussian_add_prod hfm hgm hf hg

private theorem hasLaw_observation (i : ι) : HasLaw (relayObservation H i)
    (gaussianReal 0 (1 + signalVariance H i)) (rawLetterLaw ι) := by
  let f (z : (ι → ℝ) × ℝ) := z.1 i
  let g (x : ℝ × (ι → ℝ)) := relayMean H i (0, x)
  have hfm : Measurable f := (measurable_pi_apply i).comp measurable_fst
  have hgm : Measurable g := (measurable_relayMean H i).comp (measurable_const.prodMk measurable_id)
  have hf : HasLaw f (gaussianReal 0 1) ((relayLaw ι).prod (gaussianReal 0 1)) :=
    (hasLaw_std_eval i).fun_comp measurePreserving_fst.hasLaw
  have he : relayObservation H i = fun p : RawLetter ι => f p.1 + g p.2 := by
    funext p
    simp only [relayObservation, relayMean, f, g, add_comm (p.1.1 i)]
  rw [he]
  exact hasLaw_gaussian_add_prod hfm hgm hf (hasLaw_inputMean H i)

theorem hasLaw_relayReproduction (i : ι) : HasLaw (relayReproduction H i)
    (gaussianReal 0 (proposalVariance H i)) (letterLaw ι) := by
  have hq := hasLaw_std_eval i
  have hv : proposalVariance H i = 1 + signalVariance H i + 1 := by
    unfold proposalVariance signalVariance
    ring
  rw [hv]
  exact hasLaw_gaussian_add_prod (measurable_relayObservation H i) (measurable_pi_apply i)
    (hasLaw_observation H i) hq

theorem hasLaw_relayReproduction_sub_observation (i : ι) :
    HasLaw (fun w : Letter ι => relayReproduction H i w - relayObservation H i w.1)
      (gaussianReal 0 1) (letterLaw ι) := by
  have hq := hasLaw_std_eval i
  simpa only [relayReproduction, add_sub_cancel_left] using hq.fun_comp measurePreserving_snd.hasLaw

theorem hasLaw_relayReproduction_sub_mean (i : ι) :
    HasLaw (fun w : Letter ι => relayReproduction H i w - relayMean H i w.1)
      (gaussianReal 0 2) (letterLaw ι) := by
  let f (w : RawLetter ι) := w.1.1 i
  have hfm : Measurable f := (measurable_pi_apply i).comp measurable_fst.fst
  have hf : HasLaw f (gaussianReal 0 1) (rawLetterLaw ι) :=
    (hasLaw_std_eval i).fun_comp
      (measurePreserving_fst.hasLaw.fun_comp measurePreserving_fst.hasLaw)
  have hq := hasLaw_std_eval i
  have h := hasLaw_gaussian_add_prod hfm (measurable_pi_apply i) hf hq
  have he : (fun w : Letter ι => relayReproduction H i w - relayMean H i w.1) =
      (fun w : Letter ι => f w.1 + w.2 i) := by
    funext w
    unfold relayReproduction relayObservation f
    ring
  simpa only [he, one_add_one_eq_two] using h

/-- Compression score of the true reproduction under the common one-letter network law. -/
noncomputable def relayCompressionScore (i : ι) (w : Letter ι) : ℝ :=
  gaussianCompressionScore (proposalVariance H i) (relayReproduction H i w)
    (relayReproduction H i w - relayObservation H i w.1)

theorem measurable_relayCompressionScore (i : ι) : Measurable (relayCompressionScore H i) :=
  measurable_gaussianCompressionScore _ (measurable_relayReproduction H i)
    ((measurable_relayReproduction H i).sub ((measurable_relayObservation H i).comp measurable_fst))

theorem integrable_relayCompressionScore (i : ι) :
    Integrable (relayCompressionScore H i) (letterLaw ι) :=
  integrable_gaussianCompressionScore (hasLaw_relayReproduction H i)
    (hasLaw_relayReproduction_sub_observation H i)

theorem integral_relayCompressionScore (i : ι) :
    (∫ w, relayCompressionScore H i w ∂letterLaw ι) = Real.log (proposalVariance H i : ℝ) / 2 :=
  integral_gaussianCompressionScore (proposalVariance_ne_zero H i)
    (hasLaw_relayReproduction H i) (hasLaw_relayReproduction_sub_observation H i)

end Networks.NoisyCover
