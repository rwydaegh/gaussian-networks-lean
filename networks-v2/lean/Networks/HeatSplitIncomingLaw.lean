import Networks.HeatDensityNormalize
import Mathlib.Probability.Independence.CharacteristicFunction
import Networks.HeatShiftKernel

/-! Scale a signal and its independent Gaussian noise by the same number
and add a second, independent Gaussian. The resulting covariance includes
both scaled and fresh noise. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel MeasureTheory ProbabilityTheory Matrix
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {N H : Matrix (Fin n) (Fin n) ℝ}

/-- The linear combination of two independent Gaussians, expressed as
scaling the first input followed by the additive Gaussian kernel. -/
theorem gaussianSmooth_scaled_gaussian (m : Space n) (hH : H.PosSemidef)
    (a : ℝ) (hN : N.PosSemidef) :
    gaussianSmooth N ((multivariateGaussian m H).map (fun x => a • x)) =
      multivariateGaussian (a • m) (a ^ 2 • H + N) := by
  have hf : Measurable (fun x : Space n => a • x) := by fun_prop
  have hi : IsProbabilityMeasure ((multivariateGaussian m H).map (fun x => a • x)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [gaussianSmooth, addNoise_eq_map_prod]
  apply Measure.ext_of_charFun
  funext x
  have hq : (a • x : Space n) ⬝ᵥ H *ᵥ (a • x : Space n) =
      a ^ 2 * (x ⬝ᵥ H *ᵥ x) := by
    change (a • (x : Fin n → ℝ)) ⬝ᵥ H *ᵥ (a • (x : Fin n → ℝ)) = _
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, sq, smul_eq_mul]
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_smul,
    charFun_multivariateGaussian hH, charFun_multivariateGaussian hN,
    charFun_multivariateGaussian ((hH.smul (sq_nonneg a)).add hN),
    ← Complex.exp_add, hq, real_inner_smul_left, real_inner_smul_right,
    inner_zero_right, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 1
  push_cast
  ring

private theorem incoming_comp_sum {Ω : Type*} (s : Finset Ω)
    (κ : Kernel (Space n) (Space n)) (μ : Ω → Measure (Space n)) :
    κ ∘ₘ (∑ ω ∈ s, μ ω) = ∑ ω ∈ s, κ ∘ₘ μ ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Measure.comp_add, ih]

/-- The same operation on a finite mixture leaves the mixture weights
unchanged and updates the covariance of every component. -/
theorem gaussianSmooth_scaled_mixture {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (X : Ω → Space n) (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω)
    (a : ℝ) (hN : N.PosDef) :
    gaussianSmooth N ((densityMeasure (mixtureDensity p X H)).map (fun x => a • x)) =
      densityMeasure (mixtureDensity p (fun ω => a • X ω) (a ^ 2 • H + N)) := by
  have hsum : (a ^ 2 • H + N).PosDef := by
    rw [add_comm]
    exact hN.add_posSemidef (hH.posSemidef.smul (sq_nonneg a))
  have hf : Measurable (fun x : Space n => a • x) := by fun_prop
  unfold densityMeasure
  rw [mixtureDensity_measure X hH hp, mixtureDensity_measure _ hsum hp,
    Measure.map_finset_sum hf.aemeasurable]
  unfold gaussianSmooth addNoise
  rw [incoming_comp_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Measure.map_smul _ hf.aemeasurable, Measure.comp_smul]
  exact congrArg (fun μ : Measure (Space n) => ENNReal.ofReal (p ω) • μ)
    (gaussianSmooth_scaled_gaussian (X ω) hH.posSemidef a hN.posSemidef)

end Networks.Heat
