import Networks.HeatFaintRegressionGaussian
import Networks.HeatFaintCovariances

/-! The two Gaussian-reference conditional laws for the auxiliary observation. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
variable {U W Z : Ξ → Space n}

/-- The conditional law of the smoothed word given the auxiliary observation
under the independent Gaussian reference for the word and its additive noise. -/
theorem faintReference_forward {R V : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (hV : V.PosSemidef) (hRV : (R + V).PosDef)
    (hK : (faintForwardCovariance R V).PosDef)
    (hU : Measurable U) (hW : Measurable W) (hUW : IndepFun U W μ)
    (hUL : HasLaw U (multivariateGaussian 0 R) μ)
    (hWL : HasLaw W (multivariateGaussian 0 V) μ) :
    μ.map (fun ω => (U ω + W ω, U ω)) =
      (multivariateGaussian 0 (R + V)) ⊗ₘ gaussianAffineKernel
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (R * (R + V)⁻¹))
        (faintForwardCovariance R V) := by
  have hgg := gaussian_linear_pair hUL.hasGaussianLaw hWL.hasGaussianLaw hUW 1 1 1 0
  simp only [one_smul, zero_smul, add_zero] at hgg
  have hY := hasLaw_linear_multivariateGaussian hR hV hUL hWL hUW 1 1
  simp only [one_smul, one_pow, add_zero] at hY
  have hmean : ∫ ω, U ω ∂μ = 0 := by
    rw [hUL.integral_eq, integral_id_multivariateGaussian]
  have hcross (i j : Fin n) :
      cov[(fun ω => U ω i), (fun ω => (U ω + W ω) j); μ] = R i j := by
    have hb := covariance_linear_pair hUL.hasGaussianLaw hWL.hasGaussianLaw hUW 1 0 1 1 i j
    simpa only [one_smul, zero_smul, add_zero, one_mul, zero_mul,
      covariance_eval_hasLaw_gaussian hR hUL] using hb
  rw [← faintForwardCovariance_eq_schur hR.isHermitian] at hK ⊢
  exact gaussianPair_compProd_of_covariances (hU.add hW) hU hgg hRV hY hmean
    (covariance_eval_hasLaw_gaussian hR hUL) hcross hK

end Networks.Heat
