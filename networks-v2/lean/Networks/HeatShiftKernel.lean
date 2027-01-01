import Letters.Channel
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Addition of independent noise as a Markov kernel. -/

noncomputable section

namespace Networks.Heat

open MeasureTheory ProbabilityTheory InformationTheory
open Letters.Channel (Space)

/-- The kernel that independently adds noise with law `Γ`. -/
def addNoiseKernel {n : ℕ} (Γ : Measure (Space n)) : Kernel (Space n) (Space n) :=
  (Kernel.id ×ₖ Kernel.const (Space n) Γ).map (fun p : Space n × Space n => p.1 + p.2)

instance {n : ℕ} (Γ : Measure (Space n)) [IsProbabilityMeasure Γ] :
    IsMarkovKernel (addNoiseKernel Γ) := by
  unfold addNoiseKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Each kernel value is a translate of the noise law. -/
theorem addNoiseKernel_apply {n : ℕ} (Γ : Measure (Space n)) [IsFiniteMeasure Γ]
    (x : Space n) : addNoiseKernel Γ x = Γ.map (fun z => x + z) := by
  rw [addNoiseKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The law of an independent sum. -/
def addNoise {n : ℕ} (Γ μ : Measure (Space n)) : Measure (Space n) :=
  addNoiseKernel Γ ∘ₘ μ

theorem addNoise_eq_map_prod {n : ℕ} (Γ μ : Measure (Space n))
    [IsFiniteMeasure Γ] [IsFiniteMeasure μ] :
    addNoise Γ μ = (μ.prod Γ).map (fun p : Space n × Space n => p.1 + p.2) := by
  rw [addNoise, addNoiseKernel, ← Measure.map_comp _ _ (by fun_prop),
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]

/-- Independent smoothing by any common noise law reduces relative entropy. -/
theorem klDiv_addNoise_le {n : ℕ} (Γ μ ν : Measure (Space n)) [IsProbabilityMeasure Γ]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (addNoise Γ μ) (addNoise Γ ν) ≤ klDiv μ ν :=
  klDiv_comp_right_le μ ν (addNoiseKernel Γ)

/-- The kernel for adding a centered multivariate Gaussian with covariance `M`. -/
abbrev gaussianNoiseKernel {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Kernel (Space n) (Space n) := addNoiseKernel (multivariateGaussian 0 M)

/-- The law after adding a fresh Gaussian with covariance `M`. -/
abbrev gaussianSmooth {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : Measure (Space n)) :
    Measure (Space n) := addNoise (multivariateGaussian 0 M) μ

@[simp] theorem gaussianNoiseKernel_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Space n) : gaussianNoiseKernel M x = multivariateGaussian x M := by
  rw [gaussianNoiseKernel, addNoiseKernel_apply]
  unfold multivariateGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

end Networks.Heat
