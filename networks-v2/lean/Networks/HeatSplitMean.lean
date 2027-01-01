import Networks.HeatSplitTC
import Networks.HeatSplitGaussian
import Networks.HeatSplitLaw

/-! Marginals and the normalized sum of independently smoothed signals. -/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory ProbabilityTheory Letters.Channel
open Capacity.NoiseComparison (densityMeasure)

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- The normalized sum commutes with the addition of independent standard
Gaussian blocks. This identity holds for any joint input law. -/
theorem noised_map_sum (hι : 0 < Fintype.card ι) (μ : Measure (ι → Space n)) :
    (noised μ).map (fun y => (Real.sqrt (Fintype.card ι))⁻¹ • ∑ i, y i) =
      ((μ.map (fun y => (Real.sqrt (Fintype.card ι))⁻¹ • ∑ i, y i)).prod
        (stdGaussian (Space n))).map (fun y => y.1 + y.2) := by
  let f := fun y : ι → Space n => (Real.sqrt (Fintype.card ι))⁻¹ • ∑ i, y i
  have hf : Measurable f := by unfold f; fun_prop
  have he := Measure.map_prod_map μ (Measure.pi (fun _ : ι => stdGaussian (Space n))) hf hf
  have hG : (Measure.pi (fun _ : ι => stdGaussian (Space n))).map f =
      stdGaussian (Space n) := std_sum_law ι n hι
  rw [hG] at he
  rw [noised, he, Measure.map_map hf (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun g => Measure.map g _) ?_
  funext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.map_apply, f, Pi.add_apply, Finset.sum_add_distrib, smul_add]

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {p : Ω → ℝ}

/-- The output of one sender is the mixture for its own finite signal. -/
theorem noised_marginal (hp : p ∈ Posterior.simplex Ω) (X : Ω → ι → Space n) (i : ι) :
    (noised ((LupinDiscrete.law p).map X)).map (Function.eval i) =
      densityMeasure (mixtureDensity p (fun ω => X ω i) 1) := by
  rw [noised_eval, Measure.map_map (measurable_pi_apply i) (measurable_of_finite X)]
  exact mixture_law hp (fun ω => X ω i)

/-- The normalized sum has the signal mixture at unit noise variance. -/
theorem noised_mean (hι : 0 < Fintype.card ι) (hp : p ∈ Posterior.simplex Ω)
    (X : Ω → ι → Space n) :
    (noised ((LupinDiscrete.law p).map X)).map
      (fun y => (Real.sqrt (Fintype.card ι))⁻¹ • ∑ i, y i) =
      densityMeasure (mixtureDensity p
        (fun ω => (Real.sqrt (Fintype.card ι))⁻¹ • ∑ i, X ω i) 1) := by
  rw [noised_map_sum hι, Measure.map_map (by fun_prop) (measurable_of_finite X)]
  exact mixture_law hp (fun ω => (Real.sqrt (Fintype.card ι))⁻¹ • ∑ i, X ω i)

end Networks.Heat.Split
