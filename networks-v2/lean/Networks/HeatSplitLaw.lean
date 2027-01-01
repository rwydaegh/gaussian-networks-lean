import Networks.HeatDensityWhite
import Networks.HeatTransportKnothe

/-!
For a finite signal, convolving its law with standard Gaussian noise
gives the white mixture used in the heat argument. The same density
computes its divergence to any nonsingular centered Gaussian.
-/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal

variable {n : ℕ} {Ω : Type} [Fintype Ω] {p : Ω → ℝ}
  {H : Matrix (Fin n) (Fin n) ℝ}

/-- The finite mixture is the law of the noisy observation after mapping
the input atoms into their physical signal space. -/
theorem mixture_law [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hp : p ∈ Posterior.simplex Ω) (X : Ω → Space n) :
    (((LupinDiscrete.law p).map X).prod (stdGaussian (Space n))).map (fun y => y.1 + y.2) =
      densityMeasure (mixtureDensity p X 1) := by
  have hX : Measurable X := measurable_of_finite _
  let : IsProbabilityMeasure (LupinDiscrete.law p) := LupinDiscrete.law_probability hp
  let : IsProbabilityMeasure ((LupinDiscrete.law p).map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have he : mixtureDensity p X 1 = Letters.Smoothed.density (LupinDiscrete.law p) X := by
    funext y
    simpa [CoreScore.LupinNormalization.noiseDensity] using
      mixtureDensity_white_eq_noiseDensity X (s := 1) zero_lt_one hp.1 hp.2 y
  rw [he, ← Letters.GaussianChannel.density_map _ hX]
  exact Letters.Smoothed.observation_law measurable_id

theorem mixture_klDiv_finite (hp : p ∈ Posterior.simplex Ω)
    (X : Ω → Space n) (hH : H.PosDef) :
    klDiv (densityMeasure (mixtureDensity p X 1)) (densityMeasure (gaussianDensity H)) ≠ ∞ ∧
    (klDiv (densityMeasure (mixtureDensity p X 1))
      (densityMeasure (gaussianDensity H))).toReal =
        densityKL (mixtureDensity p X 1) (gaussianDensity H) := by
  have hG : densityMeasure (gaussianDensity H) = multivariateGaussian 0 H := by
    simpa only [densityMeasure, sub_zero] using gaussianDensity_measure 0 hH
  rw [hG]
  simpa only [sub_zero] using mixture_density_klDiv X Matrix.PosDef.one 0 hH hp.1 hp.2

theorem mixture_klDiv_toReal (hp : p ∈ Posterior.simplex Ω)
    (X : Ω → Space n) (hH : H.PosDef) :
    (klDiv (densityMeasure (mixtureDensity p X 1))
      (densityMeasure (gaussianDensity H))).toReal =
        densityKL (mixtureDensity p X 1) (gaussianDensity H) :=
  (mixture_klDiv_finite hp X hH).2

theorem mixture_klDiv (hp : p ∈ Posterior.simplex Ω)
    (X : Ω → Space n) (hH : H.PosDef) :
    klDiv (densityMeasure (mixtureDensity p X 1)) (densityMeasure (gaussianDensity H)) =
      ENNReal.ofReal (densityKL (mixtureDensity p X 1) (gaussianDensity H)) := by
  obtain ⟨hfin, he⟩ := mixture_klDiv_finite hp X hH
  rw [← he, ENNReal.ofReal_toReal hfin]

theorem mixture_densityKL_nonneg (hp : p ∈ Posterior.simplex Ω)
    (X : Ω → Space n) (hH : H.PosDef) :
    0 ≤ densityKL (mixtureDensity p X 1) (gaussianDensity H) := by
  rw [← mixture_klDiv_toReal hp X hH]
  exact ENNReal.toReal_nonneg

end Networks.Heat.Split
