import Networks.HeatReplaceCondition
import Networks.RangeHeatDecompose

/-! Disintegrate the score pairing over the finite signal label. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Letters Letters.Channel Matrix Heat HeatFlow
open scoped ENNReal RealInnerProductSpace

variable {U I Ω : Type*} [MeasurableSpace U] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype I] [Fintype Ω] {n : ℕ}

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)

set_option maxHeartbeats 600000 in
theorem score_split_labeled {p : Ω → ℝ} (X : Ω → E) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (P : CovMatrix n) (v : I → E) (μ : Measure U) [IsProbabilityMeasure μ]
    {l : U → I} (hl : Measurable l) {Y D : U → E} (hY : Measurable Y)
    (hprod : μ.map (fun q => (l q, Y q)) = (μ.map l).prod γ)
    (hD : MemLp D 2 μ) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    let r := fun q : U × E => b • Y q.1 + Real.sqrt (1 - b ^ 2) • q.2
    let s := fun i : I => scoreMean p X hH P (v i)
    let L := fun i : I => meanScoreDerivative p X H (v i)
    let err := ∑ i, labelMass μ l i * ∫ q,
      ⟪D q.1, scoreResidual p X hH P (v i) (r q)⟫ ∂(labelFiber μ l i).prod γ
    (∫ q, ⟪D q.1, fullStandardScore p X hH (v (l q.1)) (r q)⟫ ∂μ.prod γ) =
      err + (∫ q, ⟪D q, P.toEuclideanLin (v (l q)) + s (l q)⟫ ∂μ) +
        ∫ q, ⟪D q, (L (l q)).toEuclideanLin (covarianceSqrtEquiv hH (b • Y q))⟫ ∂μ := by
  dsimp only
  let r := fun q : U × E => b • Y q.1 + Real.sqrt (1 - b ^ 2) • q.2
  let c := fun j : I => P.toEuclideanLin (v j) + scoreMean p X hH P (v j)
  let L := fun j : I => meanScoreDerivative p X H (v j)
  let F := fun q : U × E => ⟪D q.1, fullStandardScore p X hH (v (l q.1)) (r q)⟫
  let Fc := fun q : U => ⟪D q, c (l q)⟫
  let FL := fun q : U => ⟪D q, (L (l q)).toEuclideanLin (covarianceSqrtEquiv hH (b • Y q))⟫
  let F₁ := fun j (q : U × E) => ⟪D q.1, fullStandardScore p X hH (v j) (r q)⟫
  let Fc₁ := fun j (q : U) => ⟪D q, c j⟫
  let FL₁ := fun j (q : U) => ⟪D q, (L j).toEuclideanLin (covarianceSqrtEquiv hH (b • Y q))⟫
  let ν := labelFiber μ l
  let pI := labelMass μ l
  have hν (j : I) (hj : 0 < pI j) : IsProbabilityMeasure (ν j) :=
    labelFiber_isProbability μ hl hj
  have hcond (j : I) (hj : 0 < pI j) : MeasurePreserving Y (ν j) γ :=
    measurePreserving_labelFiber μ hl hY γ hprod hj
  have hd (j : I) (hj : 0 < pI j) : MemLp D 2 (ν j) :=
    memLp_labelFiber μ hD j hj
  have hpL (j : I) : ∀ᵐ q ∂ν j, l q = j := ae_labelFiber μ hl j
  have hcEq (j : I) : Fc =ᵐ[ν j] Fc₁ j := by
    filter_upwards [hpL j] with q hq
    simp [Fc, Fc₁, hq]
  have hLEq (j : I) : FL =ᵐ[ν j] FL₁ j := by
    filter_upwards [hpL j] with q hq
    simp [FL, FL₁, hq]
  have hEq (j : I) : F =ᵐ[(ν j).prod γ] F₁ j := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hpL j)] with q hq
    change l q.1 = j at hq
    simp [F, F₁, hq]
  have hFi : Integrable F (μ.prod γ) := by
    refine integrable_prod_labelFiber μ hl γ fun j hj => ?_
    let := hν j hj
    have hmp := (hcond j hj).prod (MeasurePreserving.id γ)
    have hG := (fullStandardScore_memLp X hH hp hp1 (v j)).comp_measurePreserving
      ((Chaos.mix_stdGaussian hb hb1).comp hmp)
    exact (inner_integrable ((hd j hj).comp_fst γ) hG).congr (hEq j).symm
  have hcI : Integrable Fc μ := by
    refine integrable_labelFiber μ hl fun j hj => ?_
    let := hν j hj
    exact (inner_integrable (hd j hj) (memLp_const (c j))).congr (hcEq j).symm
  have hlI : Integrable FL μ := by
    refine integrable_labelFiber μ hl fun j hj => ?_
    let := hν j hj
    have hy := IsGaussian.memLp_two_id.comp_measurePreserving (hcond j hj)
    have hi := ((hy.const_smul b).continuousLinearMap_comp
      (covarianceSqrtEquiv hH : E →L[ℝ] E)).continuousLinearMap_comp
      (toEuclideanCLM (𝕜 := ℝ) (L j))
    exact (inner_integrable (hd j hj) hi).congr (hLEq j).symm
  change (∫ q, F q ∂μ.prod γ) = _ + (∫ q, Fc q ∂μ) + ∫ q, FL q ∂μ
  rw [integral_prod_labelFiber μ hl γ hFi, integral_labelFiber μ hl hcI,
    integral_labelFiber μ hl hlI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < pI j
  · let := hν j hj
    rw [integral_congr_ae (hEq j), integral_congr_ae (hcEq j), integral_congr_ae (hLEq j),
      ← mul_add, ← mul_add]
    apply congrArg (pI j * ·)
    have hh := score_pair_decomposition X hH hp hp1 P (v j) hb hb1 (hcond j hj) (hd j hj)
    change (∫ q, F₁ j q ∂(ν j).prod γ) = _
    have hc : (∫ q, Fc₁ j q ∂ν j) = ⟪∫ q, D q ∂ν j, c j⟫ := by
      calc
        _ = ∫ q, ⟪c j, D q⟫ ∂ν j :=
          integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
        _ = _ := by rw [integral_inner ((hd j hj).integrable (by simp)), real_inner_comm]
    simp only [F₁, fullStandardScore, r]
    rw [hh, hc, show c j = P.toEuclideanLin (v j) + scoreMean p X hH P (v j) from rfl,
      inner_add_right]
    simp only [FL₁, L]
    ring
  · have hz : pI j = 0 := le_antisymm (le_of_not_gt hj) ENNReal.toReal_nonneg
    simp [pI] at hz
    simp [hz]

end Networks.HeatReplace
