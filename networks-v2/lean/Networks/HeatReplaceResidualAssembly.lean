import Networks.HeatReplaceNormalized
import Networks.HeatReplacePaddedLinear
import Networks.HeatReplaceCollected
import Networks.HeatReplaceScoreSplit
import Networks.RangeHeatExperiment

/-! Reconstruction of the score pairing from its conditional Gaussian projections. -/

noncomputable section

namespace Networks.HeatReplace.Pair

open MeasureTheory ProbabilityTheory Matrix Letters Letters.Channel
open Heat HeatFlow LupinDiscrete CoreScore Lupin Set Posterior HeatPosterior
open scoped ENNReal RealInnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    {X : Experiment V n Δ ε l T} {i : V} {C : ℝ} (P : Pair X i C)

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)
local notation "A₀" => Alphabet X.S (i,false)
local notation "noise" => replacementNoise (physicalR l) (physicalT l) (X.Z i)
local notation "weight" => marginal (fun ω : X.Atom => ω (i,false)) X.q

set_option maxHeartbeats 600000 in
theorem residualBound_of_standardized
    (α β u : ℝ) (hΩ : (noise u).PosDef) :
    let a := physicalT l / ε
    let b := Real.sqrt (4 * a)
    let K := (4 * a) • (noise u) - smallCov X i
    let μ := P.η.prod (multivariateGaussian (0 : E) K)
    let label := fun z : PairSpace X × E => z.1.1.1 (i,false)
    let D := fun z : PairSpace X × E => weakDraw X i z.1.1 - z.1.2
    let Y := fun z : PairSpace X × E =>
      b⁻¹ • (covarianceSqrtEquiv hΩ).symm (z.1.2 + z.2)
    0 < b → b < 1 →
    μ.map (fun q => (label q, Y q)) = (μ.map label).prod γ →
    P.scoreContribution u = (∫ q, ⟪D q.1, fullStandardScore X.q (X.A i) hΩ
      (X.emit (i,false) (label q.1)) (b • Y q.1 + Real.sqrt (1 - b ^ 2) • q.2)⟫ ∂μ.prod γ) →
    (∫ q, ⟪D q, (meanScoreDerivative X.q (X.A i) (noise u) (X.emit (i,false) (label q))).toEuclideanLin
      (covarianceSqrtEquiv hΩ (b • Y q))⟫ ∂μ) =
      P.contribution (fun z => meanScoreDerivative X.q (X.A i) (noise u) (X.emit (i,false) z)) →
    P.ResidualBound α β u hΩ := by
  intro a b K μ label D Y hb hb1 hprod hscore hlinear
  let Q := ((physicalR l + u) • 1 + X.C i + physicalT l • X.Z i)⁻¹
  have hm : Measurable label := by fun_prop
  have hy : Measurable Y := by fun_prop
  have hd : MemLp (fun z : PairSpace X => weakDraw X i z.1 - z.2) 2 P.η := by
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr P.modifiedCost.1
    exact (((measurable_weakDraw X i).comp measurable_fst).sub measurable_snd).aestronglyMeasurable
  have hD : MemLp D 2 μ := hd.comp_fst (multivariateGaussian 0 K)
  have he := score_split_labeled (X.A i) hΩ X.hq.1 X.hq.2 Q (X.emit (i,false)) μ hm hy hprod hD hb hb1
  dsimp only at he
  let g : X.Atom → A₀ := fun ω => ω (i,false)
  have hg : Measurable g := measurable_of_finite _
  have horig : Measurable (fun z : PairSpace X => z.1.1) :=
    measurable_fst.comp measurable_fst
  have hmarg : μ.map label = (law X.q).map g := by
    change μ.map ((g ∘ fun z : PairSpace X => z.1.1) ∘ Prod.fst) = _
    rw [← Measure.map_map (hg.comp horig) measurable_fst,
      show μ.map Prod.fst = P.η by simp [μ], ← Measure.map_map hg horig, P.atom_law]
  have hw (z : A₀) : labelMass μ label z = weight z := by
    unfold labelMass Measure.real
    rw [hmarg, Heat.Resample.map_law_eq_law_marginal X.hq hg, law_apply_singleton,
      ENNReal.toReal_ofReal (marginal_nonneg X.hq.1 g z)]
  have hss (z : A₀) (hz : 0 < weight z) :
      0 < labelMass μ label z := by rw [hw]; exact hz
  have hscalar : (∑ z, weight z * ∫ q, ‖D q‖ ^ 2 ∂labelFiber μ label z) ≤
      (24 * C + 8) * (ε * X.Fstar i) := by
    simp_rw [← hw]
    rw [← integral_labelFiber μ hm hD.norm.integrable_sq]
    change (∫ q, (fun w : PairSpace X => ‖weakDraw X i w.1 - w.2‖ ^ 2) q.1
      ∂P.η.prod (multivariateGaussian (0 : E) K)) ≤ _
    have hh := P.integral_padding_fst K
      (fun w : PairSpace X => ‖weakDraw X i w.1 - w.2‖ ^ 2)
    rw [hh]
    exact P.modifiedCost.2
  have hres := experiment_scoreResidual_pair X i α β u hΩ (labelFiber μ label)
    (fun z hz => labelFiber_isProbability μ hm (hss z hz)) hb hb1
    (Y := fun _ => Y) (D := fun _ => D)
    (fun z hz => measurePreserving_labelFiber μ hm hy γ hprod (hss z hz))
    (fun z hz => memLp_labelFiber μ hD z (hss z hz))
  dsimp only at hres
  have hconst : (∫ q, ⟪D q, Q.toEuclideanLin (X.emit (i,false) (label q)) +
      scoreMean X.q (X.A i) hΩ Q (X.emit (i,false) (label q))⟫ ∂μ) =
      P.constantContribution hΩ := by
    change (∫ q, (fun w : PairSpace X => ⟪weakDraw X i w.1 - w.2,
      Q.toEuclideanLin (X.A i w.1.1) +
        scoreMean X.q (X.A i) hΩ Q (X.A i w.1.1)⟫) q.1
      ∂P.η.prod (multivariateGaussian (0 : E) K)) = _
    have hh := P.integral_padding_fst K
      (fun w : PairSpace X => ⟪weakDraw X i w.1 - w.2,
        Q.toEuclideanLin (X.A i w.1.1) +
          scoreMean X.q (X.A i) hΩ Q (X.A i w.1.1)⟫)
    rw [hh]
    rfl
  simp_rw [hw] at he
  rw [hconst, hlinear] at he
  let z₂ := ∑ z, weight z * ∫ q, ⟪D q.1, scoreResidual X.q (X.A i) hΩ Q
    (X.emit (i,false) z) (b • Y q.1 + Real.sqrt (1 - b ^ 2) • q.2)⟫ ∂(labelFiber μ label z).prod γ
  refine ⟨z₂, ?_, ?_⟩
  · rw [hscore, he]
    change z₂ + _ + _ = _ + z₂ + _
    ring
  · have ha : 0 ≤ a := (split_variance_bounds X.reg).1.le
    have h4a : 0 ≤ 4 * a := by positivity
    have hsq : b ^ 2 = 4 * a := Real.sq_sqrt h4a
    have hh := (le_abs_self z₂).trans hres
    rw [hsq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hscalar) h4a) (Real.sqrt_nonneg _))

/-- The factor on the higher-order score pairing comes from Gaussian
smoothing after removing the constant and linear projections. -/
theorem residualBound (α β u : ℝ) (hu : 0 ≤ u) (hΩ : (noise u).PosDef) :
    P.ResidualBound α β u hΩ := by
  obtain ⟨hb, hb1⟩ := normalized_scale_bounds X
  refine P.residualBound_of_standardized α β u hΩ hb hb1
    (P.normalized_joint_law hu hΩ) (P.normalized_score_pairing u hΩ) ?_
  let b := Real.sqrt (4 * (physicalT l / ε))
  let K := (4 * (physicalT l / ε)) • (noise u) - smallCov X i
  let L : A₀ → CovMatrix n := fun z =>
    meanScoreDerivative X.q (X.A i) (noise u) (X.emit (i,false) z)
  have hn (q : PairSpace X × E) :
      covarianceSqrtEquiv hΩ (b • (b⁻¹ • (covarianceSqrtEquiv hΩ).symm (q.1.2 + q.2))) =
        q.1.2 + q.2 := by
    rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul, ContinuousLinearEquiv.apply_symm_apply]
  change (∫ q, ⟪weakDraw X i q.1.1 - q.1.2, (L (q.1.1.1 (i,false))).toEuclideanLin
    (covarianceSqrtEquiv hΩ (b • (b⁻¹ • (covarianceSqrtEquiv hΩ).symm (q.1.2 + q.2))))⟫
      ∂P.η.prod (multivariateGaussian (0 : E) K)) = P.contribution L
  simp_rw [hn]
  exact P.padded_linear_contribution K L

end Networks.HeatReplace.Pair
