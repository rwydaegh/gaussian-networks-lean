import Networks.HeatDensityNormalize
import Networks.HeatCovariance
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Moments of a finite signal smoothed by independent multivariate Gaussian noise. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory
open ProbabilityTheory (multivariateGaussian IsGaussian)
open scoped BigOperators ENNReal

namespace Networks.Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}

private theorem gaussian_coord_memLp (m : Space n) (H : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : MemLp (fun y : Space n => y i) 2 (multivariateGaussian m H) :=
  IsGaussian.memLp_dual _ (EuclideanSpace.proj i) 2 (by simp)

private theorem gaussian_coord_mean (m : Space n) (H : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : (∫ y, y i ∂multivariateGaussian m H) = m i := by
  rw [← EuclideanSpace.coe_proj, IsGaussian.integral_dual,
    ProbabilityTheory.integral_id_multivariateGaussian]
  rfl

private theorem gaussian_coord_product (m : Space n) (hH : H.PosDef) (i j : Fin n) :
    (∫ y, y i * y j ∂multivariateGaussian m H) = m i * m j + H i j := by
  have hc := ProbabilityTheory.covariance_eval_multivariateGaussian
    (μ := m) hH.posSemidef i j
  rw [ProbabilityTheory.covariance_eq_sub (gaussian_coord_memLp m H i)
    (gaussian_coord_memLp m H j), gaussian_coord_mean, gaussian_coord_mean] at hc
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp hc


/-- Integrating against the mixture reduces to one expectation for each atom. -/
theorem mixtureDensity_integrate (p : Ω → ℝ) (X : Ω → Space n) (hH : H.PosDef)
    (g : Space n → ℝ) (hg : ∀ ω, Integrable g (multivariateGaussian (X ω) H)) :
    Integrable (fun y => mixtureDensity p X H y * g y) ∧
    (∫ y, mixtureDensity p X H y * g y) =
      ∑ ω, p ω * ∫ y, g y ∂multivariateGaussian (X ω) H := by
  have hmeas (m : Space n) :
      Measurable (fun y => ENNReal.ofReal (gaussianDensity H (y - m))) := by
    unfold gaussianDensity quadratic mulVec dotProduct
    fun_prop
  have hfinite (m : Space n) :
      ∀ᵐ y ∂volume, ENNReal.ofReal (gaussianDensity H (y - m)) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hterm (ω : Ω) (_ : ω ∈ Finset.univ) :
      Integrable (fun y => p ω * (gaussianDensity H (y - X ω) * g y)) := by
    have hi := hg ω
    rw [← gaussianDensity_measure _ hH, integrable_withDensity_iff_integrable_smul'
      (hmeas _) (hfinite _)] at hi
    simp only [ENNReal.toReal_ofReal (gaussianDensity_pos hH _).le, smul_eq_mul] at hi
    exact hi.const_mul (p ω)
  simp only [mixtureDensity, Finset.sum_mul, mul_assoc]
  refine ⟨integrable_finsetSum _ hterm, ?_⟩
  rw [integral_finsetSum _ hterm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_const_mul, ← gaussianDensity_measure _ hH,
    integral_withDensity_eq_integral_toReal_smul (hmeas _) (hfinite _)]
  simp only [ENNReal.toReal_ofReal (gaussianDensity_pos hH _).le, smul_eq_mul]

/-- Every natural moment of the norm is integrable, including the mass at order zero. -/
theorem mixtureDensity_integrable_norm_pow (p : Ω → ℝ) (X : Ω → Space n) (hH : H.PosDef)
    (k : ℕ) : Integrable (fun y => mixtureDensity p X H y * ‖y‖ ^ k) := by
  refine (mixtureDensity_integrate p X hH (fun y => ‖y‖ ^ k) ?_).1
  intro ω
  exact (IsGaussian.memLp_id (multivariateGaussian (X ω) H) k (by simp)).integrable_norm_pow'

theorem mixtureDensity_integrable_coord_mul (p : Ω → ℝ) (X : Ω → Space n) (hH : H.PosDef)
    (i j : Fin n) : Integrable (fun y => mixtureDensity p X H y * (y i * y j)) := by
  refine (mixtureDensity_integrate p X hH (fun y => y i * y j) ?_).1
  exact fun ω => (gaussian_coord_memLp (X ω) H i).integrable_mul
    (gaussian_coord_memLp (X ω) H j)

/-- Gaussian smoothing preserves the expectation of each coordinate. -/
theorem mixtureDensity_first_moment (p : Ω → ℝ) (X : Ω → Space n) (hH : H.PosDef)
    (i : Fin n) : (∫ y, mixtureDensity p X H y * y i) = mean p X i := by
  rw [(mixtureDensity_integrate p X hH (fun y => y i)
    (fun ω => (gaussian_coord_memLp (X ω) H i).integrable (by simp))).2]
  simp only [gaussian_coord_mean, mean_apply]

/-- For a centered signal the second moment matrix is the sum of the two covariances. -/
theorem mixtureDensity_second_moment {p : Ω → ℝ} (X : Ω → Space n) (hH : H.PosDef)
    (hp1 : ∑ ω, p ω = 1) (hX : mean p X = 0) (i j : Fin n) :
    (∫ y, mixtureDensity p X H y * (y i * y j)) = covariance p X i j + H i j := by
  rw [(mixtureDensity_integrate p X hH (fun y => y i * y j)
    (fun ω => (gaussian_coord_memLp (X ω) H i).integrable_mul
      (gaussian_coord_memLp (X ω) H j))).2]
  simp only [gaussian_coord_product _ hH, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp1, one_mul, covariance, center_apply, hX, PiLp.zero_apply, sub_zero]

end Networks.Heat
