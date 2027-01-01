import Networks.NoisyScoreRelay
import Networks.NoisyScoreSignal
import Networks.NoisyGaussianCoordinates
import Networks.NoisyCoverLetter

/-! The one-use test evaluated by the destination for a proposed cut. -/

noncomputable section

namespace Networks.NoisyScore

open MeasureTheory NoisyGaussian NoisyTrajectory NoisyCover FullRelayChannel
open Letters.Channel (Space)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι) (S : Finset ι)

/-- The relay's noise-free signal, computed from the proposed inputs. -/
def mean (i : ι) (xs : ℝ) (x : ι → ℝ) : ℝ :=
  (H.source i : ℝ) * xs + ∑ j, (H.gain i j : ℝ) * x j

/-- Only the outside inputs and outside observations enter this argument
of the likelihood, so it remains fixed when the inside variables are redrawn. -/
def outside (p : ScalarInput ι) : Space (Fintype.card (CutIndex.Output S)) :=
  gaussianOutsideObs S p.2.2.2 p.2.2.1 -
    (H.gaussianCutExperiment S).outsideKnown.toEuclideanLin (gaussianInputOther S p.2.1)

/-- The destination's log likelihood ratio in nats. Its signal term uses the
raw destination coordinate and the compressed coordinates outside the cut.
Its remaining terms test each reproduction on the inside. -/
def score (p : ScalarInput ι) : ℝ :=
  signalScore (H.gaussianCutExperiment S) (gaussianInputCut S p.1 p.2.1) (outside H S p) +
    ∑ i ∈ S, relayScore (proposalVariance H i) (mean H i p.1 p.2.1) (p.2.2.1 i)

private theorem measurable_gather {α Ω : Type} [Fintype α] [MeasurableSpace Ω] {v : Ω → α → ℝ}
    (h : ∀ i, Measurable (fun w => v w i)) :
    Measurable fun w => gaussianGather (v w) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => h (gaussianIndices α i))

theorem measurable_outside : Measurable (outside H S) := by
  apply Measurable.sub
  · apply measurable_gather
    intro i
    cases i with
    | none => exact measurable_snd.snd.snd
    | some j => exact (measurable_pi_apply j.val).comp measurable_snd.snd.fst
  · apply (H.gaussianCutExperiment S).outsideKnown.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
    exact measurable_gather fun i => (measurable_pi_apply i.val).comp measurable_snd.fst

theorem measurable_score : Measurable (score H S) := by
  have hx : Measurable fun p : ScalarInput ι => gaussianInputCut S p.1 p.2.1 := by
    apply measurable_gather
    intro i
    cases i with
    | none => exact measurable_fst
    | some j => exact (measurable_pi_apply j.val).comp measurable_snd.fst
  unfold score
  refine Measurable.add ?_ ?_
  · have hs := (measurable_signalScore (H.gaussianCutExperiment S)).comp (hx.prodMk (measurable_outside H S))
    simp only [Function.comp_def] at hs
    exact hs
  · apply Finset.measurable_fun_sum
    intro i _
    exact measurable_relayScore (proposalVariance H i) (m := fun p : ScalarInput ι => mean H i p.1 p.2.1) (by unfold mean; fun_prop)
      ((measurable_pi_apply i).comp measurable_snd.snd.fst)

end Networks.NoisyScore
