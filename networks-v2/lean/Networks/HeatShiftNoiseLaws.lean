import Networks.HeatShiftKernel
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Addition of independent Gaussian noises adds their covariance matrices. -/

noncomputable section

namespace Networks.Heat

open MeasureTheory ProbabilityTheory Matrix
open Letters.Channel (Space)
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem addNoise_eq_conv (Γ μ : Measure (Space n)) [IsFiniteMeasure Γ] [IsFiniteMeasure μ] :
    addNoise Γ μ = μ ∗ Γ := addNoise_eq_map_prod Γ μ

theorem addNoise_addNoise (Γ₁ Γ₂ μ : Measure (Space n)) [IsFiniteMeasure Γ₁]
    [IsFiniteMeasure Γ₂] [IsFiniteMeasure μ] :
    addNoise Γ₂ (addNoise Γ₁ μ) = addNoise (addNoise Γ₂ Γ₁) μ := by
  simp only [addNoise_eq_conv, Measure.conv_assoc]

/-- The sum of a possibly shifted Gaussian and centered independent Gaussian noise. -/
theorem gaussianSmooth_gaussian {H R : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hR : R.PosSemidef) (m : Space n) :
    gaussianSmooth R (multivariateGaussian m H) = multivariateGaussian m (H + R) := by
  change addNoise (multivariateGaussian 0 R) (multivariateGaussian m H) = _
  rw [addNoise_eq_map_prod]
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_multivariateGaussian hH,
    charFun_multivariateGaussian hR, charFun_multivariateGaussian (hH.add hR), ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, add_mulVec, dotProduct_add,
    Complex.ofReal_add]
  congr 1
  ring

/-- Successive stages of independent Gaussian smoothing combine into one stage. -/
theorem gaussianSmooth_gaussianSmooth {H R : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hR : R.PosSemidef) (μ : Measure (Space n)) [IsFiniteMeasure μ] :
    gaussianSmooth R (gaussianSmooth H μ) = gaussianSmooth (H + R) μ := by
  change addNoise (multivariateGaussian 0 R) (addNoise (multivariateGaussian 0 H) μ) = _
  rw [addNoise_addNoise]
  change addNoise (gaussianSmooth R (multivariateGaussian 0 H)) μ = _
  rw [gaussianSmooth_gaussian hH hR]

end Networks.Heat
