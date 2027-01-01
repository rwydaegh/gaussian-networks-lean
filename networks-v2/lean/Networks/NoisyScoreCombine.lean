import Networks.NoisyScore
import Networks.NoisyScoreSignalMean

/-! Combine the signal and individual reproduction scores. No independence
between different reproduction scores is needed. -/

noncomputable section

namespace Networks.NoisyScore

open MeasureTheory ProbabilityTheory NoisyGaussian NoisyTrajectory NoisyCover FullRelayChannel
open Letters.Channel (Space)

variable {m n k l : ℕ} (C : CutExperiment m n k l)
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem projected_moments {U : Ω → CutExperiment.Sample m n k l}
    (hu : MeasurePreserving U μ C.law) :
    let T := fun w => signalScore C (CutExperiment.inputCut (U w))
      (C.crossing.toEuclideanLin (CutExperiment.inputCut (U w)) +
        CutExperiment.effectiveNoise (U w))
    Integrable T μ ∧ (∫ w, T w ∂μ) = C.signalInfo.toReal := by
  have hp : MeasurePreserving (fun w : CutExperiment.Sample m n k l => w.1.1) C.law
      ((multivariateGaussian 0 1).prod (multivariateGaussian 0 (noiseCov C.quantized))) := by
    refine ⟨measurable_fst.fst, ?_⟩
    change C.law.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, CutExperiment.law,
      measurePreserving_fst.map_eq, measurePreserving_fst.map_eq]
  have h := hp.comp hu
  simp only [Function.comp_def] at h
  exact signalScore_moments C (X := fun w => (U w).1.1.1) (Z := fun w => (U w).1.1.2) h

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι) (S : Finset ι)

/-- The number of inside relay reproductions counts half-bit compression
penalties. There is no reproduction for the source. -/
theorem compressionInfo_nats :
    (H.gaussianCutExperiment S).compressionInfo.toReal = (S.card : ℝ) * (Real.log 2 / 2) := by
  have h := (H.gaussianCutExperiment S).compressionInfo_value.2
  have hh : Fintype.card (GaussianInside S) = S.card := Fintype.card_coe S
  change (H.gaussianCutExperiment S).compressionInfo.toReal / Real.log 2 =
    (Fintype.card (GaussianInside S) : ℝ) / 2 at h
  conv at h => rhs; rw [hh]
  rw [div_eq_iff (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at h
  rw [h]
  ring

def trueSignal (w : Letter ι) : ℝ :=
  signalScore (H.gaussianCutExperiment S)
    (gaussianInputCut S (scalarInput H w).1 (scalarInput H w).2.1)
    (outside H S (scalarInput H w))

def trueRelay (i : ι) (w : Letter ι) : ℝ :=
  relayScore (proposalVariance H i) (relayMean H i w.1) (relayReproduction H i w)

theorem score_decomposition :
    score H S ∘ scalarInput H = fun w => trueSignal H S w + ∑ i ∈ S, trueRelay H i w := by
  funext w
  unfold Function.comp score trueSignal
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : (scalarInput H w).2.2.1 i = relayReproduction H i w := by
    simp only [scalarInput, scalarResidual, gain_self_eq_zero, Rat.cast_zero, zero_mul,
      sub_zero, relayReproduction, relayObservation, relayMean]
  rw [hz]
  rfl

theorem score_moments_of_parts
    (hs : Integrable (trueSignal H S) (letterLaw ι))
    (hsm : (∫ w, trueSignal H S w ∂letterLaw ι) = (H.gaussianCutExperiment S).signalInfo.toReal)
    (hr : ∀ i, Integrable (trueRelay H i) (letterLaw ι))
    (hrm : ∀ i, (∫ w, trueRelay H i w ∂letterLaw ι) =
      Real.log (proposalVariance H i : ℝ) / 2 - Real.log 2 / 2) :
    Integrable (score H S ∘ scalarInput H) (letterLaw ι) ∧
    (∫ w, (score H S ∘ scalarInput H) w ∂letterLaw ι) =
      (H.gaussianCutExperiment S).signalInfo.toReal -
      (H.gaussianCutExperiment S).compressionInfo.toReal +
        ∑ i ∈ S, Real.log (proposalVariance H i : ℝ) / 2 := by
  rw [score_decomposition]
  have hi := integrable_finsetSum S (fun i _ => hr i)
  refine ⟨hs.add hi, ?_⟩
  rw [integral_add hs hi, hsm, integral_finsetSum S (fun i _ => hr i)]
  simp_rw [hrm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, compressionInfo_nats]
  ring

end Networks.NoisyScore
