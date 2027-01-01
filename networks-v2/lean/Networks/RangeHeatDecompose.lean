import Networks.RangeHeatPairs

/-! The exact conditional score pairing, split before taking absolute values. -/

noncomputable section
namespace Networks.HeatFlow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Matrix Heat HeatReplace
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
variable {Ω : Type*} [Fintype Ω] {n : ℕ} {p : Ω → ℝ} {H : CovMatrix n}

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)

def fullStandardScore (p : Ω → ℝ) (X : Ω → E) (hH : H.PosDef)
    (a z : E) : E :=
  WithLp.toLp 2 (score p X H (a + covarianceSqrtEquiv hH z))

def fullScoreLinear (p : Ω → ℝ) (X : Ω → E) (hH : H.PosDef)
    (a : E) : E →L[ℝ] E :=
  (toEuclideanCLM (𝕜 := ℝ) (meanScoreDerivative p X H a)).comp
    (covarianceSqrtEquiv hH : E →L[ℝ] E)

theorem scoreResidual_eq (p : Ω → ℝ) (X : Ω → E) (hH : H.PosDef)
    (P : CovMatrix n) (a : E) :
    scoreResidual p X hH P a = fun z =>
      fullStandardScore p X hH a z - (scoreMean p X hH P a + P.toEuclideanLin a) -
        fullScoreLinear p X hH a z := by
  funext z
  let L : E →L[ℝ] E := covarianceSqrtEquiv hH
  let M := toEuclideanCLM (𝕜 := ℝ) P
  change fullStandardScore p X hH a z - M (a + L z) - scoreMean p X hH P a -
    toEuclideanCLM (𝕜 := ℝ) (meanScoreDerivative p X H a - P) (L z) =
    fullStandardScore p X hH a z - (scoreMean p X hH P a + M a) -
      toEuclideanCLM (𝕜 := ℝ) (meanScoreDerivative p X H a) (L z)
  rw [map_add, map_sub, _root_.sub_apply]
  dsimp only [M]
  abel

variable (X : Ω → Space n) (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1)
include hH hp hp1

theorem fullStandardScore_memLp (a : E) : MemLp (fullStandardScore p X hH a) 2 γ := by
  have he : fullStandardScore p X hH a = standardizedScore p X hH 0 a := by
    funext z
    simp [fullStandardScore, standardizedScore, relativeScore]
  rw [he]
  exact relativeScore_memLp X hH hp hp1 0 a

theorem smooth_score_decomposition (P : CovMatrix n) (a : E)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∀ᵐ z ∂γ, smooth t (fullStandardScore p X hH a) z =
      smooth t (scoreResidual p X hH P a) z + (scoreMean p X hH P a + P.toEuclideanLin a) +
        fullScoreLinear p X hH a (t • z) := by
  rw [scoreResidual_eq]
  exact smooth_decomposition ht ht1 _ _ (fullStandardScore_memLp X hH hp hp1 a)

theorem score_pair_decomposition (P : CovMatrix n) (a : E)
    {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    {Y D : S → E} (hY : MeasurePreserving Y μ γ) (hD : MemLp D 2 μ) :
    (∫ q, ⟪D q.1, WithLp.toLp 2 (score p X H
      (a + covarianceSqrtEquiv hH (t • Y q.1 + Real.sqrt (1 - t ^ 2) • q.2)))⟫ ∂μ.prod γ) =
    (∫ q, ⟪D q.1, scoreResidual p X hH P a
      (t • Y q.1 + Real.sqrt (1 - t ^ 2) • q.2)⟫ ∂μ.prod γ) +
    ⟪∫ q, D q ∂μ, scoreMean p X hH P a⟫ + ⟪∫ q, D q ∂μ, P.toEuclideanLin a⟫ +
    ∫ q, ⟪D q, (meanScoreDerivative p X H a).toEuclideanLin
      (covarianceSqrtEquiv hH (t • Y q))⟫ ∂μ := by
  let c := scoreMean p X hH P a + P.toEuclideanLin a
  let r := smooth t (scoreResidual p X hH P a)
  let M := fullScoreLinear p X hH a
  have hr := (scoreResidual_orthogonal X hH hp hp1 P a).1
  have hri : Integrable (fun q => ⟪D q, r (Y q)⟫) μ :=
    inner_integrable hD ((smooth_mem ht ht1 hr).comp_measurePreserving hY)
  have hci := inner_integrable hD (memLp_const c)
  have hmi : Integrable (fun q => ⟪D q, M (t • Y q)⟫) μ :=
    inner_integrable hD (((IsGaussian.memLp_two_id.const_smul t).continuousLinearMap_comp M).comp_measurePreserving hY)
  have hc : (∫ q, ⟪D q, c⟫ ∂μ) = ⟪∫ q, D q ∂μ, c⟫ := by
    calc
      _ = ∫ q, ⟪c, D q⟫ ∂μ :=
        integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
      _ = _ := by rw [integral_inner (hD.integrable (by simp)), real_inner_comm]
  have hs := smooth_pair ht ht1 hY hD (fullStandardScore_memLp X hH hp hp1 a)
  refine hs.trans ?_
  rw [smooth_pair ht ht1 hY hD hr]
  have he : (∫ q, ⟪D q, smooth t (fullStandardScore p X hH a) (Y q)⟫ ∂μ) =
      ∫ q, (⟪D q, r (Y q)⟫ + ⟪D q, c⟫) + ⟪D q, M (t • Y q)⟫ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hY.quasiMeasurePreserving.ae
      (smooth_score_decomposition X hH hp hp1 P a ht ht1)] with q hq
    rw [hq, inner_add_right, inner_add_right]
  have hsum := integral_add (hri.add hci) hmi
  simp only [Pi.add_apply] at hsum
  rw [he, hsum, integral_add hri hci, hc]
  simp only [c, inner_add_right, add_assoc]
  rfl

end Networks.HeatFlow

#print axioms Networks.HeatFlow.score_pair_decomposition

