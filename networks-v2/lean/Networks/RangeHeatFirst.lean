import Networks.RangeHeatLinear
import Networks.RangeHeatPush
import Networks.HeatReplaceRegression

/-! First-order coefficients of component scores under the standard Gaussian. -/
noncomputable section
namespace Networks.HeatFlow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Matrix Heat
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {p : Ω → ℝ} {H : CovMatrix n}

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)

theorem score_first (X : Ω → E) (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (a u v : E) :
    (∫ x, ⟪u, WithLp.toLp 2 (score p X H (a + covarianceSqrtEquiv hH x))⟫ * ⟪x,v⟫ ∂γ) =
      ⟪u,toEuclideanCLM (𝕜 := ℝ) (meanScoreDerivative p X H a) (covarianceSqrtEquiv hH v)⟫ := by
  let f (y : E) := ⟪u, WithLp.toLp 2 (score p X H y)⟫ *
    ∑ i, componentScore H (y - a) i * covarianceSqrtEquiv hH v i
  have hc : Continuous (fun y => WithLp.toLp 2 (score p X H y)) := by
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi (continuous_score X hH hp hp1))
  have hs : Continuous f := by
    have hc' : Continuous (fun y : E => ∑ i, componentScore H (y - a) i *
        covarianceSqrtEquiv hH v i) := by
      apply continuous_finsetSum
      intro i _
      have h : Continuous (fun y : E => componentScore H (y - a) i) :=
        (continuous_componentScore H i).comp (continuous_id.sub continuous_const)
      exact h.mul continuous_const
    exact (continuous_const.inner hc).mul hc'
  rw [← score_integral_inner X hH hp hp1 a u (covarianceSqrtEquiv hH v),
    gaussian_shift_integral hH a hs.measurable]
  apply integral_congr_ae
  filter_upwards with x
  simp only [f,add_sub_cancel_left,standardized_component hH]

theorem shifted_linear_first (a u v : E) (M L : E →L[ℝ] E) :
    (∫ x, ⟪u,M (a + L x)⟫ * ⟪x,v⟫ ∂γ) = ⟪u,M (L v)⟫ := by
  let B := M.comp L
  have he (x : E) : ⟪u,M (a + L x)⟫ * ⟪x,v⟫ =
      ⟪u,M a⟫ * ⟪x,v⟫ + ⟪u,B x⟫ * ⟪x,v⟫ := by
    rw [map_add,inner_add_right,add_mul]; rfl
  have hiv : Integrable (fun x : E => ⟪x,v⟫) γ :=
    (IsGaussian.memLp_two_id.inner_const v).integrable (by simp)
  have hz : (∫ x : E, ⟪x,v⟫ ∂γ) = 0 := by
    have h := integral_inner (𝕜 := ℝ)
      (show Integrable (fun x : E => x) γ from IsGaussian.integrable_id) v
    rw [integral_congr_ae (ae_of_all _ fun x => real_inner_comm v x), h,
      integral_id_stdGaussian, inner_zero_right]
  have hb : Integrable (fun x : E => ⟪u,B x⟫ * ⟪x,v⟫) γ :=
    ((IsGaussian.memLp_two_id.continuousLinearMap_comp B).const_inner u).integrable_mul
      (IsGaussian.memLp_two_id.inner_const v)
  simp_rw [he]
  rw [integral_add (hiv.const_mul _) hb,integral_const_mul,hz,mul_zero,zero_add]
  exact HeatReplace.gaussian_linear_first B u v

end Networks.HeatFlow

