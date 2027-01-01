import Networks.HeatSplitRetained
import Networks.HeatSplitComponent
import Networks.HeatSplitTriple
import Networks.HeatSplitSwap

/-! Disintegrate the physical pair with the retained observation first.
After reducing the gain of B', the reversed pair has exactly the finite
Gaussian regression kernel from the score argument. -/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory ProbabilityTheory Letters.Channel LupinDiscrete
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal

variable {n : ℕ} {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {p : Ω → ℝ}

theorem forward_eq (hp : p ∈ Posterior.simplex Ω) (A B : Ω → Space n) :
    faintRetainedMeasure p A B ⊗ₘ (forward p A B).condKernel = forward p A B := by
  rw [← forward_fst hp A B]
  exact (forward p A B).disintegrate (forward p A B).condKernel

theorem retained_probability (hp : p ∈ Posterior.simplex Ω) (A B : Ω → Space n) :
    IsProbabilityMeasure (faintRetainedMeasure p A B) := by
  rw [← forward_fst hp A B]
  let := forward_probability hp A B
  infer_instance

theorem forward_gain (hp : p ∈ Posterior.simplex Ω) (A B : Ω → Space n)
    {s : ℝ} (hs : 0 ≤ s) (hs3 : 3 * s ≤ 1) :
    (faintRetainedMeasure p A B ⊗ₘ
      (faintGainKernel (1 - 3*s) (Real.sqrt s) ∘ₖ (forward p A B).condKernel)).map Prod.swap =
      densityMeasure (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1) ⊗ₘ
        faintAuxKernel p A B s := by
  let : IsProbabilityMeasure (faintRetainedMeasure p A B) := retained_probability hp A B
  have ha : Measurable A := measurable_of_finite _
  have hb : Measurable B := measurable_of_finite _
  let f := fun z : Ω × Space n => (B z.1, A z.1 + z.2)
  let g := fun z : (Space n × Space n) × Space n => (z.1.1 + z.2 + z.1.2,z.1.1 + z.2)
  let h := fun z : (Space n × Space n) × Space n => (Real.sqrt s • z.1.2 + z.2,z.1.1)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hh : Measurable h := by unfold h; fun_prop
  rw [gain_swap,forward_eq hp,← faintComponentLaw_sum_eq_compProd hp.1 hp.2 A B hs3]
  rw [forward,smoothFirst_eq_map_prod,Measure.map_map (by fun_prop) (by fun_prop)]
  refine (triple_image hp (stdGaussian (Space n))
    (multivariateGaussian (0 : Space n) ((3 : ℝ) • 1))
    (multivariateGaussian (0 : Space n) ((1-3*s) • 1)) hf hg hh).trans ?_
  exact Finset.sum_congr rfl fun ω _ => congrArg (fun μ => ENNReal.ofReal (p ω) • μ)
    (component A B hs hs3 ω)

end Networks.Heat.Split
