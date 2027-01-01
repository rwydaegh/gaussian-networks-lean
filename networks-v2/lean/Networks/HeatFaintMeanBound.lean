import Networks.HeatTransportMean
import Networks.HeatShiftChain

/-! Entropy controls the conditional mean of a noisy auxiliary observation. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {n : ℕ}
  [MeasurableSpace.CountableOrCountablyGenerated α (Space n)]

/-- The expected squared conditional mean error is controlled by joint
relative entropy when the reference conditionals are Gaussian. -/
theorem lintegral_conditional_mean_sq_le_joint_kl
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel α (Space n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (m : α → Space n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ v : Space n, v ⬝ᵥ H *ᵥ v ≤ M * ‖v‖ ^ 2)
    (hκ : ∀ᵐ a ∂μ, Integrable (fun y => y) (κ a))
    (hη : ∀ᵐ a ∂μ, η a = multivariateGaussian (m a) H) :
    (∫⁻ a, ENNReal.ofReal (‖(∫ y, y ∂κ a) - m a‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (2 * M) * klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  have hM2 : 0 < 2 * M := mul_pos (by norm_num) hM
  have hpoint : ∀ᵐ a ∂μ, ENNReal.ofReal (‖(∫ y, y ∂κ a) - m a‖ ^ 2) ≤
      ENNReal.ofReal (2 * M) * klDiv (κ a) (η a) := by
    filter_upwards [hκ, hη] with a ha hb
    have hi := HeatTransport.gaussian_mean_kl_le hH hM hbound (m a) (κ a) ha
    rw [← hb] at hi
    have hm := mul_le_mul_right hi (ENNReal.ofReal (2 * M))
    rwa [← ENNReal.ofReal_mul hM2.le, mul_div_cancel₀ _ hM2.ne'] at hm
  calc
    _ ≤ ∫⁻ a, ENNReal.ofReal (2 * M) * klDiv (κ a) (η a) ∂μ := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (2 * M) * ∫⁻ a, klDiv (κ a) (η a) ∂μ :=
      lintegral_const_mul _ (measurable_kernel_klDiv κ η)
    _ ≤ _ := by
      rw [klDiv_compProd_eq_add_lintegral']
      exact mul_le_mul_right le_add_self _

/-- Real-valued conditional mean estimate for finite joint divergence. -/
theorem integral_conditional_mean_sq_le_joint_kl
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel α (Space n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (m : α → Space n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ v : Space n, v ⬝ᵥ H *ᵥ v ≤ M * ‖v‖ ^ 2)
    (hκ : ∀ᵐ a ∂μ, Integrable (fun y => y) (κ a))
    (hη : ∀ᵐ a ∂μ, η a = multivariateGaussian (m a) H)
    (hInt : Integrable (fun a => ‖(∫ y, y ∂κ a) - m a‖ ^ 2) μ)
    (hKL : klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) ≠ ∞) :
    (∫ a, ‖(∫ y, y ∂κ a) - m a‖ ^ 2 ∂μ) ≤
      (2 * M) * (klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η)).toReal := by
  have h := lintegral_conditional_mean_sq_le_joint_kl μ ν κ η m hH hM hbound hκ hη
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)] at h
  have hf : ENNReal.ofReal (2 * M) * klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKL
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * M)] using
    (ENNReal.ofReal_le_iff_le_toReal hf).mp h

end Networks.Heat
