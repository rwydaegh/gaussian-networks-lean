import Networks.HeatSplitGain

/-! Transform a law of (B', W) into the weak observation and the
auxiliary sum in precisely the order used by the posterior regression. -/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory ProbabilityTheory Letters.Channel

theorem gain_swap_of_forward {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (κ : Kernel (Space n) (Space n)) [IsMarkovKernel κ] (v a : ℝ)
    (J : Measure (Space n × Space n)) [SFinite J]
    (hJ : μ ⊗ₘ κ = J.map (fun p => (p.1 + p.2,p.1))) :
    (μ ⊗ₘ (faintGainKernel v a ∘ₖ κ)).map Prod.swap =
      (J.prod (multivariateGaussian (0 : Space n) (v • 1))).map
        (fun p => (a • p.1.1 + p.2, p.1.1 + p.1.2)) := by
  let G := multivariateGaussian (0 : Space n) (v • 1)
  have he : MeasurePreserving (fun p => (p.1 + p.2,p.1)) J (μ ⊗ₘ κ) :=
    ⟨by fun_prop,hJ.symm⟩
  let f : (Space n × Space n) × Space n → Space n × Space n :=
    fun p => (a • p.1.2 + p.2, p.1.1)
  have hf : MeasurePreserving f ((μ ⊗ₘ κ).prod G) (((μ ⊗ₘ κ).prod G).map f) :=
    ⟨by unfold f; fun_prop,rfl⟩
  exact (gain_swap μ κ v a).trans (hf.comp (he.prod (MeasurePreserving.id G))).map_eq.symm

end Networks.Heat.Split
