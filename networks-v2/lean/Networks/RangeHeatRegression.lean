import Networks.RangeHeatFirst
import Networks.RangeHeatEnergy
import Networks.RangeHeatFisher

/-! Regression coefficient of the relative score in standardized coordinates. -/

noncomputable section
namespace Networks.HeatFlow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Matrix Heat
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
variable {Ω : Type*} [Fintype Ω] {n : ℕ} {p : Ω → ℝ} {H : CovMatrix n}

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)

theorem relativeScore_first (X : Ω → E) (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (P : CovMatrix n) (a u v : E) :
    (∫ x, ⟪u, relativeScore p X H P (a + covarianceSqrtEquiv hH x)⟫ * ⟪x,v⟫ ∂γ) =
      ⟪u,toEuclideanCLM (𝕜 := ℝ) (meanScoreDerivative p X H a - P)
        (covarianceSqrtEquiv hH v)⟫ := by
  let L : E →L[ℝ] E := covarianceSqrtEquiv hH
  let M := toEuclideanCLM (𝕜 := ℝ) P
  let F (x : E) := relativeScore p X H P (a + L x)
  let G (x : E) := M (a + L x)
  have hF : MemLp F 2 γ := relativeScore_memLp X hH hp hp1 P a
  have ha : MemLp (fun x => a + L x) 2 γ :=
    (memLp_const a).add (IsGaussian.memLp_two_id.continuousLinearMap_comp L)
  have hG : MemLp G 2 γ := ha.continuousLinearMap_comp M
  have hi {k : E → E} (hk : MemLp k 2 γ) :
      Integrable (fun x => ⟪u,k x⟫ * ⟪x,v⟫) γ :=
    (hk.const_inner u).integrable_mul (IsGaussian.memLp_two_id.inner_const v)
  have he (x : E) : F x + G x = WithLp.toLp 2 (score p X H (a + L x)) := by
    change (WithLp.toLp 2 (score p X H (a + L x)) - M (a + L x)) + M (a + L x) = _
    exact sub_add_cancel _ _
  rw [map_sub, _root_.sub_apply,inner_sub_right,eq_sub_iff_add_eq]
  change (∫ x, ⟪u,F x⟫ * ⟪x,v⟫ ∂γ) + ⟪u,M (L v)⟫ = _
  rw [← shifted_linear_first a u v M L]
  change (∫ x, ⟪u,F x⟫ * ⟪x,v⟫ ∂γ) + (∫ x, ⟪u,G x⟫ * ⟪x,v⟫ ∂γ) = _
  rw [← integral_add (hi hF) (hi hG), ← score_first X hH hp hp1 a u v]
  apply integral_congr_ae
  filter_upwards with x
  rw [← add_mul, ← inner_add_right, he]
  rfl

end Networks.HeatFlow

#print axioms Networks.HeatFlow.relativeScore_first

