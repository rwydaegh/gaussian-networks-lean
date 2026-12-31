import Letters.Channel
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Energy of a Gaussian word, including singular covariance matrices. -/

noncomputable section

namespace Capacity.Channel

open Matrix MeasureTheory ProbabilityTheory Letters.Channel
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

theorem sqrt_mul_transpose_sqrt {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  have ht : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa using (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).1.eq
  rw [ht, CFC.sqrt_mul_sqrt_self S hS.nonneg]

def gaussianInput (S : Matrix (Fin n) (Fin n) ℝ) : Space n → Space n :=
  (CFC.sqrt S).toEuclideanLin

@[fun_prop]
theorem measurable_gaussianInput (S : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (gaussianInput S) :=
  (CFC.sqrt S).toEuclideanLin.continuous_of_finiteDimensional.measurable

theorem law_gaussianInput (S : Matrix (Fin n) (Fin n) ℝ) :
    MeasurePreserving (gaussianInput S) (stdGaussian (Space n)) (multivariateGaussian 0 S) where
  measurable := measurable_gaussianInput S
  map_eq := by
    simp only [multivariateGaussian, zero_add]
    rfl

theorem integrable_gaussianInput (S : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun x => ‖gaussianInput S x‖ ^ 2) (stdGaussian (Space n)) := by
  have hi : Integrable (fun x : Space n => ‖x‖ ^ 2) (multivariateGaussian 0 S) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  exact (law_gaussianInput S).integrable_comp_of_integrable hi

theorem energy_gaussianInput {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∫ x, ‖gaussianInput S x‖ ^ 2 ∂(stdGaussian (Space n)) = S.trace := by
  have hm : Measurable (fun x : Space n => ‖x‖ ^ 2) := by fun_prop
  refine ((law_gaussianInput S).hasLaw.integral_comp hm.aestronglyMeasurable).trans ?_
  have hi (i : Fin n) : Integrable (fun x : Space n => (x i) ^ 2)
      (multivariateGaussian 0 S) := by
    have h : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 (S i i).toNNReal) :=
      IsGaussian.memLp_two_id.integrable_sq
    exact (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)).integrable_comp_of_integrable h
  simp only [EuclideanSpace.real_norm_sq_eq, trace, diag_apply]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := variance_eval_multivariateGaussian (μ := 0) hS i
  have hz : ∫ x : Space n, x i ∂(multivariateGaussian 0 S) = 0 := by
    exact ((measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)).hasLaw.integral_comp
      measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal
  rw [variance_eq_integral (by fun_prop), hz] at he
  simpa using he

end Capacity.Channel
