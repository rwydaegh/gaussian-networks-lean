import Networks.HeatPredictFinite
import Networks.HeatPredictLift
import Networks.HeatTransportKnothe
import Networks.LupinMixture

/-! Lift Gaussian transportation to the predicted displacement of each word. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace Networks.Heat

open Posterior HeatPosterior

private theorem sum_smul_pullback {Ω U E : Type*} [Fintype Ω] [Fintype U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Ω → ℝ) (g : Ω → U) (v : U → E) :
    ∑ y, marginal g p y • v y = ∑ ω, p ω • v (g ω) := by
  simp only [marginal, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

/-- The conditioned reference measures and displacement means of the Gaussian
comparison. This statement retains the reference kernel for the subsequent
mutual-information estimate. -/
theorem exists_gaussianComponentMeans_of_mixture {Ω U : Type*} [Fintype Ω] [Fintype U]
    {n : ℕ} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (g : Ω → U) (a : U → Space n) (B : Ω → Space n)
    (ha : (∑ ω, p ω • a (g ω)) = 0) (hB : (∑ ω, p ω • B ω) = 0)
    (N : Matrix (Fin n) (Fin n) ℝ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hKL : klDiv (LupinMixture.mix p (fun ω => multivariateGaussian (a (g ω) + B ω) N))
      (multivariateGaussian 0 H) ≠ ∞) :
    ∃ (κ : U → Measure (Space n)) (r : U → Space n),
      (∀ y, IsProbabilityMeasure (κ y)) ∧ (∀ y, Integrable id (κ y)) ∧
      LupinMixture.mix (marginal g p) κ = multivariateGaussian 0 H ∧
      (∀ y, marginal g p y ≠ 0 →
        r y + (∫ z, z ∂κ y) = a y + meanGiven p g B y) ∧
      (∑ ω, p ω • r (g ω)) = 0 ∧
      weightedL2 p (r ∘ g) ≤ Real.sqrt (2 * ‖H‖ *
        (klDiv (LupinMixture.mix p (fun ω => multivariateGaussian (a (g ω) + B ω) N))
          (multivariateGaussian 0 H)).toReal) := by
  let ν := fun ω => multivariateGaussian (a (g ω) + B ω) N
  let ρ := multivariateGaussian (0 : Space n) H
  let μ := LupinMixture.mix p ν
  let q := marginal g p
  let : IsProbabilityMeasure μ := LupinMixture.probability_mix p ν hp hp1
  have hν (ω : Ω) : Integrable id (ν ω) := IsGaussian.integrable_id
  have hρ : Integrable id ρ := IsGaussian.integrable_id
  obtain ⟨η, hηprob, hηi, hηmix, hηm⟩ := exists_grouped_mixture p hp g ν ρ hν hρ
  obtain ⟨π, hπ, hπfst, hπsnd, hπi, hπcost⟩ := gaussian_transport μ 0 hH hKL
  have hfst : π.map Prod.fst = ∑ y, ENNReal.ofReal (q y) • η y := hπfst.trans hηmix.symm
  obtain ⟨κ, r, hκprob, hκi, hκmix, hmean, hκmean, hrcost⟩ :=
    exists_componentMeans_of_mixture q (marginal_nonneg hp g) η ρ π hfst hπsnd hηi hρ hπi
  have hηmean : (∑ y, q y • (∫ z, z ∂η y)) = 0 := by
    have hηI : Integrable id (∑ y, ENNReal.ofReal (q y) • η y) :=
      integrable_finsetSum_measure.mpr fun y _ => (hηi y).smul_measure ENNReal.ofReal_ne_top
    have hνI : Integrable id (∑ ω, ENNReal.ofReal (p ω) • ν ω) :=
      integrable_finsetSum_measure.mpr fun ω _ => (hν ω).smul_measure ENNReal.ofReal_ne_top
    calc
      _ = ∫ z, id z ∂(∑ y, ENNReal.ofReal (q y) • η y) :=
        (integral_fintype_mixture (marginal_nonneg hp g) hηI).symm
      _ = ∫ z, id z ∂(∑ ω, ENNReal.ofReal (p ω) • ν ω) := by rw [hηmix]
      _ = ∑ ω, p ω • (a (g ω) + B ω) := by
        rw [integral_fintype_mixture hp hνI]
        simp only [ν, integral_id_multivariateGaussian']
      _ = 0 := by simp only [smul_add, Finset.sum_add_distrib, ha, hB, add_zero]
  have hκzero : (∑ y, q y • (∫ z, z ∂κ y)) = 0 := by
    exact hκmean.trans integral_id_multivariateGaussian
  refine ⟨κ, r, hκprob, hκi, hκmix, fun y hy => ?_, ?_, ?_⟩
  · have hy' := lt_of_le_of_ne (marginal_nonneg hp g y) (Ne.symm hy)
    rw [hmean, hηm y hy']
    change meanGiven p g (fun ω => ∫ z, z ∂ν ω) y = _
    simp only [ν, integral_id_multivariateGaussian, meanGiven_add]
    rw [show (fun ω => a (g ω)) = a ∘ g by rfl, meanGiven_comp p g a hy]
  · rw [← sum_smul_pullback p g r]
    calc
      _ = (∑ y, q y • (r y + (∫ z, z ∂κ y))) - ∑ y, q y • (∫ z, z ∂κ y) := by
        simp only [smul_add, Finset.sum_add_distrib, add_sub_cancel_right]
        rfl
      _ = 0 := by simp only [hmean, hηmean, hκzero, sub_zero]
  · unfold weightedL2
    simp only [Function.comp_apply]
    rw [← marginal_sum_mul p g (fun y => ‖r y‖ ^ 2)]
    exact Real.sqrt_le_sqrt (hrcost.trans hπcost)

end Networks.Heat
