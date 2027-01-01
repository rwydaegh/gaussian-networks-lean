import Networks.NoisyScoreCombine
import Networks.NoisyCoverNetwork
import Networks.NoisyGaussianCutObservations

/-! The exact packing score expectation on the shared scalar experiment. -/

noncomputable section

namespace Networks.NoisyScore

open MeasureTheory ProbabilityTheory NoisyGaussian NoisyTrajectory NoisyCover FullRelayChannel

/-- At fixed transmitted inputs, this is the log of the conditional
reproduction density divided by the proposed marginal density. -/
theorem relayScore_eq_log_ratio (v : NNReal) (hv : v ≠ 0) (m z : ℝ) :
    relayScore v m z = Real.log (gaussianPDFReal m 2 z / gaussianPDFReal 0 v z) := by
  have h := congrArg ENNReal.toReal (gaussianPDF_mul_relayScore hv m z)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    toReal_gaussianPDF, toReal_gaussianPDF] at h
  rw [← h, mul_div_cancel_left₀ _ (gaussianPDFReal_pos 0 v z hv).ne', Real.log_exp]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι) (S : Finset ι)

theorem trueSignal_moments :
    Integrable (trueSignal H S) (letterLaw ι) ∧
    (∫ w, trueSignal H S w ∂letterLaw ι) = (H.gaussianCutExperiment S).signalInfo.toReal := by
  let C := H.gaussianCutExperiment S
  let U := H.toGaussianCutSample S
  have he : trueSignal H S = fun w => signalScore C (CutExperiment.inputCut (U w))
      (C.crossing.toEuclideanLin (CutExperiment.inputCut (U w)) +
        CutExperiment.effectiveNoise (U w)) := by
    funext w
    have hh : outside H S (scalarInput H w) =
        C.crossing.toEuclideanLin (CutExperiment.inputCut (U w)) +
          CutExperiment.effectiveNoise (U w) := by
      rw [outside, gaussianOutsideObs_scalarInput, CutExperiment.outsideObs]
      exact add_sub_cancel_right _ _
    rw [trueSignal, hh]
    rfl
  rw [he]
  exact projected_moments C (H.toGaussianCutSample_measurePreserving S)

omit [DecidableEq ι] in
theorem trueRelay_integrable (i : ι) : Integrable (trueRelay H i) (letterLaw ι) := by
  have hh := integrable_relayScore (μ := letterLaw ι) (v := proposalVariance H i)
    (z := relayReproduction H i) (m := fun w : Letter ι => relayMean H i w.1)
    (hasLaw_relayReproduction H i) (hasLaw_relayReproduction_sub_mean H i)
  unfold trueRelay
  exact hh

omit [DecidableEq ι] in
theorem integral_trueRelay (i : ι) : (∫ w, trueRelay H i w ∂letterLaw ι) =
    Real.log (proposalVariance H i : ℝ) / 2 - Real.log 2 / 2 := by
  have hh := integral_relayScore (μ := letterLaw ι) (v := proposalVariance H i)
    (z := relayReproduction H i) (m := fun w : Letter ι => relayMean H i w.1)
    (proposalVariance_ne_zero H i) (hasLaw_relayReproduction H i)
    (hasLaw_relayReproduction_sub_mean H i)
  unfold trueRelay
  exact hh

theorem integrable_score : Integrable (score H S ∘ scalarInput H) (letterLaw ι) :=
  (score_moments_of_parts H S (trueSignal_moments H S).1 (trueSignal_moments H S).2
    (trueRelay_integrable H) (integral_trueRelay H)).1

/-- All rates are in nats. The inside sum is the sum of the covering means. -/
theorem integral_score :
    (∫ w, score H S (scalarInput H w) ∂letterLaw ι) =
      (H.gaussianCutExperiment S).signalInfo.toReal -
      (H.gaussianCutExperiment S).compressionInfo.toReal +
        ∑ i ∈ S, Real.log (proposalVariance H i : ℝ) / 2 :=
  (score_moments_of_parts H S (trueSignal_moments H S).1 (trueSignal_moments H S).2
    (trueRelay_integrable H) (integral_trueRelay H)).2

/-- Subtracting the actual one-use covering expectations leaves exactly the
conditional-information cut difference on this channel. -/
theorem integral_score_sub_cover :
    (∫ w, score H S (scalarInput H w) ∂letterLaw ι) -
      (∑ i ∈ S, ∫ w, relayCompressionScore H i w ∂letterLaw ι) =
    (H.gaussianCutExperiment S).signalInfo.toReal -
      (H.gaussianCutExperiment S).compressionInfo.toReal := by
  simp_rw [integral_score, integral_relayCompressionScore, add_sub_cancel_right]

theorem integral_score_sub_cover_bits :
    ((∫ w, score H S (scalarInput H w) ∂letterLaw ι) -
      (∑ i ∈ S, ∫ w, relayCompressionScore H i w ∂letterLaw ι)) / Real.log 2 =
    (H.gaussianCutExperiment S).score := by
  rw [integral_score_sub_cover, CutExperiment.score]

end Networks.NoisyScore
