import Networks.HeatPredict
import Networks.HeatPredictGaussianLift
import Networks.HeatPredictInformation

/-! Prediction by comparison with a bounded-covariance Gaussian. -/

noncomputable section

open scoped ENNReal BigOperators Classical Matrix.Norms.L2Operator
open Letters.Channel Matrix MeasureTheory ProbabilityTheory InformationTheory
open Networks.Posterior Networks.HeatPosterior
open Capacity.NoiseComparison (densityMeasure)

namespace Networks.Heat

variable {Ω U V J K : Type*}
variable [Fintype Ω] [Fintype U] [Fintype V] [Fintype J] [Fintype K]
variable {n : ℕ} {N H : Matrix (Fin n) (Fin n) ℝ}

theorem predictionSplit_gaussian {p : Ω → ℝ} (hp : p ∈ simplex Ω)
    (g : Ω → U) (rest : Ω → J) (a : U → Space n) (B : Ω → Space n)
    (ha : (∑ ω, p ω • a (g ω)) = 0) (hB : (∑ ω, p ω • B ω) = 0)
    (hN : N.PosDef) (hH : H.PosDef) {M D E : ℝ} (hM : 0 < M) (hbound : ‖H‖ ≤ M)
    (hD : entropy (marginal g p) + entropy (marginal rest p) -
      entropy (marginal (fun ω => (g ω, rest ω)) p) ≤ D)
    (hE : densityKL (mixtureDensity p (fun ω => a (g ω) + B ω) N) (gaussianDensity H) ≤ E) :
    PredictionSplit p g rest a B (Real.sqrt (2 * M * E)) (Real.sqrt (2 * M * D)) := by
  let X := fun ω => a (g ω) + B ω
  let μ := LupinMixture.mix p (fun ω => multivariateGaussian (X ω) N)
  have heq : densityMeasure (mixtureDensity p X N) = μ :=
    mixtureDensity_measure X hN hp.1
  obtain ⟨hk, hkl⟩ := mixture_density_klDiv X hN 0 hH hp.1 hp.2
  rw [heq] at hk hkl
  obtain ⟨κ, r, hpκ, hiκ, hmixκ, hmean, hcenter, hcost⟩ :=
    exists_gaussianComponentMeans_of_mixture hp.1 hp.2 g a B ha hB N hH hk
  let : ∀ y, IsProbabilityMeasure (κ y) := hpκ
  let z := fun y => ∫ x, x ∂κ y
  refine ⟨⟨r, z, hmean, hcenter, ?_, ?_⟩⟩
  · have hklle : (klDiv μ (multivariateGaussian 0 H)).toReal ≤ E := by
      simpa only [hkl, sub_zero, X] using hE
    have hc : 2 * ‖H‖ * (klDiv μ (multivariateGaussian 0 H)).toReal ≤ 2 * M * E := by
      calc
        _ ≤ 2 * M * (klDiv μ (multivariateGaussian 0 H)).toReal :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by norm_num))
            ENNReal.toReal_nonneg
        _ ≤ _ := mul_le_mul_of_nonneg_left hklle (by positivity)
    exact hcost.trans (Real.sqrt_le_sqrt hc)
  · apply Real.le_sqrt_of_sq_le
    exact (predict_gaussian_information hp g rest κ hiκ hH.posSemidef hmixκ hM hbound).trans
      (mul_le_mul_of_nonneg_left hD (by positivity))

end Networks.Heat
