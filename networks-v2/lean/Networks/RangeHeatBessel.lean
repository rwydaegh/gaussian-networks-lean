import Networks.RangeHeatRegression
import Networks.HeatReplaceProjected
import Networks.HeatReplaceLinearCenter

/-! Bessel's estimate for the linear and residual terms of the relative
score, summed with the actual mixture weights. -/

noncomputable section
namespace Networks.HeatFlow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Matrix Heat HeatReplace
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
variable {Ω : Type*} [Fintype Ω] {n : ℕ} {p : Ω → ℝ} {H : CovMatrix n}

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)

def standardizedScore (p : Ω → ℝ) (X : Ω → E) (hH : H.PosDef)
    (P : CovMatrix n) (a : E) (x : E) : E :=
  relativeScore p X H P (a + covarianceSqrtEquiv hH x)

def scoreLinear (p : Ω → ℝ) (X : Ω → E) (hH : H.PosDef)
    (P : CovMatrix n) (a : E) : E →L[ℝ] E :=
  (toEuclideanCLM (𝕜 := ℝ) (meanScoreDerivative p X H a - P)).comp
    (covarianceSqrtEquiv hH : E →L[ℝ] E)

def scoreResidual (p : Ω → ℝ) (X : Ω → E) (hH : H.PosDef)
    (P : CovMatrix n) (a x : E) : E :=
  standardizedScore p X hH P a x - (∫ y, standardizedScore p X hH P a y ∂γ) -
    scoreLinear p X hH P a x

private theorem linear_energy_lower (hH : H.PosDef)
    (hhalf : (H - (1/2 : ℝ) • (1 : CovMatrix n)).PosSemidef) (B : CovMatrix n) :
    froSq B ≤ 2 * ∫ z, ‖toEuclideanCLM (𝕜 := ℝ) B (covarianceSqrtEquiv hH z)‖ ^ 2 ∂γ := by
  have he : (∫ z, ‖toEuclideanCLM (𝕜 := ℝ) B (covarianceSqrtEquiv hH z)‖ ^ 2 ∂γ) =
      ((Bᴴ * B) * H).trace := by
    rw [← gaussian_linear_secondMoment B hH.posSemidef]
    unfold secondMoment
    have hm : multivariateGaussian (0 : E) H = (γ).map (covarianceSqrtEquiv hH) := by
      simp only [multivariateGaussian,zero_add]
      exact congrArg (fun f : E → E => Measure.map f γ)
        (funext fun x => (covarianceSqrtEquiv_apply hH x).symm)
    rw [hm,integral_map (covarianceSqrtEquiv hH).continuous.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : E => ‖B.toEuclideanLin x‖ ^ 2) ((γ).map (covarianceSqrtEquiv hH)) by fun_prop)]
    rfl
  rw [he]
  have htrace := (hhalf.conjTranspose_mul_mul_same Bᴴ).trace_nonneg
  rw [conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,trace_sub,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul] at htrace
  rw [trace_mul_comm B Bᴴ,trace_mul_cycle] at htrace
  unfold froSq
  linarith

variable (X : Ω → Space n) (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1)
include hH hp hp1

theorem scoreResidual_orthogonal (P : CovMatrix n) (a : E) :
    MemLp (scoreResidual p X hH P a) 2 γ ∧
      (∫ x, scoreResidual p X hH P a x ∂γ) = 0 ∧
      ∀ u v : E, (∫ x, ⟪u,scoreResidual p X hH P a x⟫ * ⟪x,v⟫ ∂γ) = 0 :=
  regression_residual (B := scoreLinear p X hH P a)
    (relativeScore_memLp X hH hp hp1 P a) (relativeScore_first X hH hp hp1 P a)

theorem score_energy_split (P : CovMatrix n) (a : E) :
    (∫ z, ‖scoreResidual p X hH P a z‖ ^ 2 ∂γ) +
      ‖∫ z, standardizedScore p X hH P a z ∂γ‖ ^ 2 +
      (∫ z, ‖scoreLinear p X hH P a z‖ ^ 2 ∂γ) =
      ∫ z, ‖standardizedScore p X hH P a z‖ ^ 2 ∂γ :=
  regression_energy (B := scoreLinear p X hH P a)
    (relativeScore_memLp X hH hp hp1 P a) (relativeScore_first X hH hp hp1 P a)

variable {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    (hcov : ∀ i j : Fin n, (∫ y : Space n, mixtureDensity p X H y * y i * y j) = K i j)
include hK hcov

theorem residual_energy :
    (∑ ω, p ω * ∫ z, ‖scoreResidual p X hH K⁻¹ (X ω) z‖ ^ 2 ∂γ) ≤
      relativeFisher p X H K := by
  rw [← relativeScore_energy X hH hp hp1 hK hcov]
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
  change _ ≤ ∫ z, ‖standardizedScore p X hH K⁻¹ (X ω) z‖ ^ 2 ∂γ
  rw [← score_energy_split X hH hp hp1]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))

variable (hhalf : (H - (1/2 : ℝ) • (1 : CovMatrix n)).PosSemidef)
include hhalf

theorem bessel_bound :
    (∑ ω, p ω * froSq (ι := Fin n) (meanScoreDerivative p X H (X ω) - K⁻¹)) ≤
      2 * relativeFisher p X H K := by
  rw [← relativeScore_energy X hH hp hp1 hK hcov,Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [mul_left_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hp ω)
  refine (linear_energy_lower hH hhalf _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change _ ≤ ∫ z, ‖standardizedScore p X hH K⁻¹ (X ω) z‖ ^ 2 ∂γ
  rw [← score_energy_split X hH hp hp1]
  exact le_add_of_nonneg_left (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))

theorem centered_bessel :
    (∑ ω, p ω * froSq (ι := Fin n) (meanScoreDerivative p X H (X ω) - fisher p X H)) ≤
      2 * relativeFisher p X H K := by
  have he := weighted_froSq_sub_mean (ι := Fin n) p hp1
    (fun ω => meanScoreDerivative p X H (X ω) - K⁻¹)
  have he' : (∑ ω, p ω • (meanScoreDerivative p X H (X ω) - K⁻¹)) =
      fisher p X H - K⁻¹ := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hp1,one_smul,
      average_meanScoreDerivative X hH hp hp1]
  rw [he'] at he
  simp only [sub_sub_sub_cancel_right] at he
  rw [he]
  exact (sub_le_self _ (froSq_nonneg _)).trans (bessel_bound X hH hp hp1 hK hcov hhalf)

end Networks.HeatFlow

#print axioms Networks.HeatFlow.residual_energy
#print axioms Networks.HeatFlow.centered_bessel

