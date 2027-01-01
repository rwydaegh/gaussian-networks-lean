import Networks.RangeHeatBessel
import Networks.HeatReplaceConstant
import Networks.HeatReplaceResidual

/-! Marginalizing the conditional score estimates over the observed word. -/

noncomputable section
namespace Networks.HeatFlow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Matrix Heat HeatReplace
open HeatPosterior Posterior CoreScore
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Classical

variable {Ω I : Type*} [Fintype Ω] [Fintype I] {n : ℕ} {p : Ω → ℝ} {H : CovMatrix n}

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)

def scoreMean (p : Ω → ℝ) (X : Ω → E) (hH : H.PosDef)
    (P : CovMatrix n) (a : E) : E :=
  ∫ z, standardizedScore p X hH P a z ∂γ

variable (X : Ω → Space n) (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    (hcov : ∀ i j : Fin n, (∫ y : Space n, mixtureDensity p X H y * y i * y j) = K i j)

include hH hp hp1 hK hcov

theorem scoreMean_energy :
    power p (fun ω => scoreMean p X hH K⁻¹ (X ω)) ≤ relativeFisher p X H K := by
  rw [← relativeScore_energy X hH hp hp1 hK hcov]
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
  change _ ≤ ∫ z, ‖standardizedScore p X hH K⁻¹ (X ω) z‖ ^ 2 ∂γ
  rw [← score_energy_split X hH hp hp1]
  exact le_trans (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))

variable (g : Ω → I) (v : I → Space n) (hX : ∀ ω, X ω = v (g ω))
include hX

theorem marginal_scoreMean_energy :
    power (marginal g p) (fun i => scoreMean p X hH K⁻¹ (v i)) ≤
      relativeFisher p X H K := by
  rw [marginal_power]
  simpa only [power, Function.comp_apply, hX] using scoreMean_energy X hH hp hp1 hK hcov

theorem marginal_scoreResidual_pair {S : Type*} [MeasurableSpace S]
    (μ : I → Measure S) (hμ : ∀ i, 0 < marginal g p i → IsProbabilityMeasure (μ i))
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    {Y D : I → S → E} (hY : ∀ i, 0 < marginal g p i → MeasurePreserving (Y i) (μ i) γ)
    (hD : ∀ i, 0 < marginal g p i → MemLp (D i) 2 (μ i)) :
    |∑ i, marginal g p i * ∫ q, ⟪D i q.1, scoreResidual p X hH K⁻¹ (v i)
        (t • Y i q.1 + Real.sqrt (1 - t ^ 2) • q.2)⟫ ∂(μ i).prod γ| ≤
      t ^ 2 * Real.sqrt (∑ i, marginal g p i * ∫ q, ‖D i q‖ ^ 2 ∂μ i) *
        Real.sqrt (relativeFisher p X H K) := by
  have hr i := scoreResidual_orthogonal X hH hp hp1 K⁻¹ (v i)
  refine (weighted_residual_pair_bound_positive (marginal g p) (marginal_nonneg hp g) μ hμ ht ht1
    hY hD (fun i => (hr i).1) (fun i => (hr i).2.1) (fun i => (hr i).2.2)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  rw [marginal_sum_mul p g (fun i => ∫ z, ‖scoreResidual p X hH K⁻¹ (v i) z‖ ^ 2 ∂γ)]
  simpa only [hX] using residual_energy X hH hp hp1 hK hcov

end Networks.HeatFlow

#print axioms Networks.HeatFlow.marginal_scoreMean_energy
#print axioms Networks.HeatFlow.marginal_scoreResidual_pair
