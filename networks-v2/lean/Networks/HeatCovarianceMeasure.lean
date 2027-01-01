import Networks.HeatCovariance
import Networks.LupinDiscrete

/-! The finite sums defining the heat covariance and power agree with the
corresponding integrals for the finite probability law. -/

noncomputable section

open scoped BigOperators
open MeasureTheory Letters.Channel Networks.Posterior Networks.LupinDiscrete

namespace Networks.Heat

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

theorem integral_finiteLaw (p : Ω → ℝ) (hp : p ∈ simplex Ω) (f : Ω → ℝ) :
    (∫ ω, f ω ∂law p) = ∑ ω, p ω * f ω := by
  let μ := law p
  let : IsProbabilityMeasure μ := law_probability hp
  have hi : Integrable f μ := by
    rw [← Measure.sum_smul_dirac μ]
    exact integrable_sum_dirac (fun _ => measure_ne_top _ _) (hasSum_fintype _).summable
  rw [integral_fintype hi]
  change ∑ ω, mass μ ω * f ω = _
  rw [show mass μ = p from mass_law hp.1]

theorem mean_apply_integral (p : Ω → ℝ) (hp : p ∈ simplex Ω) (X : Ω → Space n) (i : Fin n) :
    mean p X i = ∫ ω, X ω i ∂law p := by
  rw [integral_finiteLaw p hp, mean_apply]

theorem power_integral (p : Ω → ℝ) (hp : p ∈ simplex Ω) (X : Ω → Space n) :
    power p X = ∫ ω, ‖X ω‖ ^ 2 ∂law p := by
  rw [integral_finiteLaw p hp, power]

theorem covariance_apply_integral (p : Ω → ℝ) (hp : p ∈ simplex Ω) (X : Ω → Space n)
    (i j : Fin n) :
    covariance p X i j =
      ∫ ω, center p X ω i * center p X ω j ∂law p := by
  rw [integral_finiteLaw p hp, covariance]

/-- A measurable observation of the finite atoms has the same energy as
the weighted sum over the atoms. -/
theorem power_map_integral (p : Ω → ℝ) (hp : p ∈ simplex Ω)
    {Y : Type*} [MeasurableSpace Y] (z : Ω → Y) (hz : Measurable z)
    (X : Y → Space n) (hX : Measurable X) :
    power p (X ∘ z) = ∫ y, ‖X y‖ ^ 2 ∂(law p).map z := by
  rw [integral_map hz.aemeasurable (hX.norm.pow_const _).aestronglyMeasurable]
  exact power_integral p hp (X ∘ z)

end Networks.Heat
