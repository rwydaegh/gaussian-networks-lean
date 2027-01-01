import Networks.HeatFaintSmooth

/-! The kernel form and the independent-noise form of the same joint observation. -/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory ProbabilityTheory Letters.Channel

/-- Apply the weak gain to the conditional signal, add an independent Gaussian,
and retain the conditioning variable as the second coordinate. -/
theorem gain_swap {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (κ : Kernel (Space n) (Space n)) [IsMarkovKernel κ] (v a : ℝ) :
    (μ ⊗ₘ (faintGainKernel v a ∘ₖ κ)).map Prod.swap =
      ((μ ⊗ₘ κ).prod (multivariateGaussian (0 : Space n) (v • 1))).map
        (fun p => (a • p.1.2 + p.2, p.1.1)) := by
  ext s hs
  have hf : Measurable (fun p : (Space n × Space n) × Space n =>
      (a • p.1.2 + p.2, p.1.1)) := by fun_prop
  rw [Measure.map_apply measurable_swap hs, Measure.map_apply hf hs,
    Measure.compProd_apply (hs.preimage measurable_swap), Measure.prod_apply (hs.preimage hf),
    Measure.lintegral_compProd (measurable_measure_prodMk_left (hs.preimage hf))]
  refine lintegral_congr fun x => ?_
  have hsec := (hs.preimage measurable_swap).preimage
    (measurable_prodMk_left (x := x))
  rw [Kernel.comp_apply' _ _ _ hsec]
  refine lintegral_congr fun y => ?_
  rw [faintGainKernel, Kernel.comap_apply, gaussianNoiseKernel, addNoiseKernel_apply,
    Measure.map_apply (by fun_prop) hsec]
  rfl

end Networks.Heat.Split
