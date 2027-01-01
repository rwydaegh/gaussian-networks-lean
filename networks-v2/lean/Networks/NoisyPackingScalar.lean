import Networks.NoisyPackingIID
import Networks.NoisyScore

/-! Gaussian false alarms. Integrate the independent relay proposals first,
holding all the transmitted inputs fixed. The remaining signal term has
unit mean for every fixed outside observation. -/

noncomputable section

namespace Networks.NoisyPacking

open MeasureTheory ProbabilityTheory NoisyCode NoisyTrajectory Letters.Channel NoisyCover
open NoisyScore FullRelayChannel
open scoped ENNReal NNReal Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι) (S : Finset ι)

private theorem outside_splice (x : ScalarInput ι) (w : FreshLetter ι) :
    outside H S (spliceLetter S x w) = outside H S x := by
  have hx : gaussianInputOther S (refresh (↑S) x.2.1 w.1.2) = gaussianInputOther S x.2.1 := by
    unfold gaussianInputOther
    apply congrArg gaussianGather
    funext i
    exact refresh_of_notMem _ _ i.property
  have hy : gaussianOutsideObs S x.2.2.2 (refresh (↑S) x.2.2.1 w.2) =
      gaussianOutsideObs S x.2.2.2 x.2.2.1 := by
    unfold gaussianOutsideObs
    apply congrArg gaussianGather
    funext i
    cases i with
    | none => rfl
    | some i => exact refresh_of_notMem _ _ i.property
  simp only [outside, spliceLetter, hx, hy]

private theorem score_splice (x : ScalarInput ι) (w : FreshLetter ι) :
    score H S (spliceLetter S x w) =
      signalScore (H.gaussianCutExperiment S) (gaussianInputCut S w.1.1 w.1.2) (outside H S x) +
        ∑ i ∈ S, relayScore (proposalVariance H i)
          (mean H i w.1.1 (refresh (↑S) x.2.1 w.1.2)) (w.2 i) := by
  have hx : gaussianInputCut S (spliceLetter S x w).1 (spliceLetter S x w).2.1 =
      gaussianInputCut S w.1.1 w.1.2 := by
    unfold gaussianInputCut
    apply congrArg gaussianGather
    funext i
    cases i with
    | none => rfl
    | some i => exact refresh_of_mem _ _ i.property
  rw [score, hx, outside_splice]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => ?_)
  exact congrArg (relayScore _ _) (refresh_of_mem _ _ (show i ∈ (↑S : Set ι) from hi))

omit [DecidableEq ι] in
private theorem relay_normalized (u : ι → ℝ) :
    (∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (∑ i ∈ S, relayScore (proposalVariance H i)
      (u i) (y i))) ∂Measure.pi (fun i => gaussianReal 0 (proposalVariance H i))) = 1 := by
  let p := fun i => gaussianReal 0 (proposalVariance H i)
  let g (i : ι) (z : ℝ) := ENNReal.ofReal (Real.exp (relayScore (proposalVariance H i) (u i) z))
  have hg (i : ι) : Measurable (g i) :=
    (measurable_relayScore _ measurable_const measurable_id).exp.ennreal_ofReal
  have hi := iIndepFun_pi (μ := p) (X := g) (fun i => (hg i).aemeasurable)
  simp_rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S _ hi
    (fun i => (hg i).comp (measurable_pi_apply i))]
  refine Finset.prod_eq_one fun i _ => ?_
  exact ((measurePreserving_eval p i).lintegral_comp (hg i)).trans
    (lintegral_exp_relayScore (proposalVariance_ne_zero H i) (u i))

/-- The factorization holds at every frozen complement. This avoids
conditioning the test on a null event in a continuous alphabet. -/
theorem lintegral_exp_score_splice (x : ScalarInput ι)
    (hp : MeasurePreserving (fun p : ℝ × (ι → ℝ) => gaussianInputCut S p.1 p.2)
      ((gaussianReal 0 1).prod (relayLaw ι))
      (gaussianUnit (Fintype.card (CutIndex.Input S)))) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (score H S (spliceLetter S x w)))
      ∂freshLetterLaw (proposalVariance H)) = 1 := by
  have hm := ((measurable_score H S).comp (measurable_spliceLetter S x)).exp.ennreal_ofReal
  have hg : Measurable (fun z => ENNReal.ofReal (Real.exp
      (signalScore (H.gaussianCutExperiment S) z (outside H S x)))) :=
    ((measurable_signalScore _).comp (measurable_id.prodMk measurable_const)).exp.ennreal_ofReal
  refine (lintegral_prod _ hm.aemeasurable).trans ?_
  refine Eq.trans ?_ ((hp.lintegral_comp hg).trans
    (lintegral_exp_signalScore (H.gaussianCutExperiment S) (outside H S x)))
  apply lintegral_congr
  intro u
  let m := fun i => mean H i u.1 (refresh (↑S) x.2.1 u.2)
  simp only [Function.comp_apply, score_splice, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, relay_normalized H S m, mul_one]

end Networks.NoisyPacking
