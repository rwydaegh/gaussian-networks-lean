import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-! Conditional Kullback–Leibler divergence for kernels with a measurable
Radon–Nikodym derivative, and data processing after forgetting the conditioning variable. -/

noncomputable section

namespace Networks.Heat

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

section ConditionalKL

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- Conditional KL is measurable when the kernel Radon–Nikodym derivatives are measurable. -/
theorem measurable_kernel_klDiv (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measurable (fun a => klDiv (κ a) (η a)) := by
  classical
  let f : α × β → ℝ≥0∞ := fun p => ENNReal.ofReal (klFun ((κ.rnDeriv η p.1 p.2).toReal))
  have hf : Measurable f :=
    (continuous_klFun.measurable.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
  have hpiecewise : (fun a => klDiv (κ a) (η a)) =
      {a | κ a ≪ η a}.piecewise (fun a => ∫⁻ b, f (a, b) ∂η a) (fun _ => ∞) := by
    funext a
    by_cases hac : κ a ≪ η a
    · rw [Set.piecewise, ite_eq_left (show a ∈ {a | κ a ≪ η a} from hac),
        klDiv_eq_lintegral_klFun_of_ac hac]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
      simp only [f, hb]
    · rw [Set.piecewise, ite_eq_right (show a ∉ {a | κ a ≪ η a} from hac),
        klDiv_of_not_ac hac]
  rw [hpiecewise]
  exact (hf.lintegral_kernel_prod_right' (κ := η)).piecewise
    (Kernel.measurableSet_absolutelyContinuous κ η) measurable_const

/-- With the same first marginal, joint divergence is expected conditional divergence. -/
theorem klDiv_compProd_same_eq_lintegral (μ : Measure α) (κ η : Kernel α β)
    [IsFiniteMeasure μ] [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : ∀ᵐ a ∂μ, κ a ≪ η a) :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  have hac : μ ⊗ₘ κ ≪ μ ⊗ₘ η := Measure.AbsolutelyContinuous.compProd_right hκ
  have hm : Measurable (fun p : α × β =>
      ENNReal.ofReal (klFun ((κ.rnDeriv η p.1 p.2).toReal))) :=
    (continuous_klFun.measurable.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc
    _ = ∫⁻ p, ENNReal.ofReal (klFun ((κ.rnDeriv η p.1 p.2).toReal)) ∂(μ ⊗ₘ η) := by
      apply lintegral_congr_ae
      filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
      rw [hp]
    _ = _ := by
      rw [Measure.lintegral_compProd hm]
      apply lintegral_congr_ae
      filter_upwards [hκ] with a ha
      rw [klDiv_eq_lintegral_klFun_of_ac ha]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
      rw [hb]

/-- The chain rule with the conditional term expressed as an extended integral. -/
theorem klDiv_compProd_eq_add_lintegral (μ ν : Measure α) (κ η : Kernel α β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : ∀ᵐ a ∂μ, κ a ≪ η a) :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_same_eq_lintegral μ κ η hκ]

/-- Processing both joint laws by a common measurable map preserves the chain-rule bound. -/
theorem klDiv_map_compProd_le_add_lintegral {γ : Type*} [MeasurableSpace γ]
    (μ ν : Measure α) (κ η : Kernel α β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsMarkovKernel κ] [IsMarkovKernel η] (hκ : ∀ᵐ a ∂μ, κ a ≪ η a)
    {f : α × β → γ} (hf : Measurable f) :
    klDiv ((μ ⊗ₘ κ).map f) ((ν ⊗ₘ η).map f) ≤
      klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  rw [← klDiv_compProd_eq_add_lintegral μ ν κ η hκ]
  exact klDiv_map_le _ _ hf

/-- The expected conditional KL is infinite when conditional absolute continuity fails
on a set of positive measure. -/
theorem lintegral_kernel_klDiv_eq_top (μ : Measure α) (κ η : Kernel α β)
    [IsMarkovKernel κ] [IsMarkovKernel η] (hκ : ¬ (∀ᵐ a ∂μ, κ a ≪ η a)) :
    (∫⁻ a, klDiv (κ a) (η a) ∂μ) = ∞ := by
  apply lintegral_eq_top_of_measure_eq_top_ne_zero (measurable_kernel_klDiv κ η).aemeasurable
  contrapose hκ
  exact ae_iff.mpr (measure_mono_null (fun a ha => klDiv_of_not_ac ha) hκ)

/-- The integral chain rule includes the case of infinite conditional divergence. -/
theorem klDiv_compProd_eq_add_lintegral' (μ ν : Measure α) (κ η : Kernel α β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  by_cases hκ : ∀ᵐ a ∂μ, κ a ≪ η a
  · exact klDiv_compProd_eq_add_lintegral μ ν κ η hκ
  have hac : ¬ μ ⊗ₘ κ ≪ ν ⊗ₘ η := fun h => hκ h.kernel_of_compProd
  rw [klDiv_of_not_ac hac, lintegral_kernel_klDiv_eq_top μ κ η hκ, add_top]

/-- An almost-everywhere bound for the conditional divergence gives a bound for joint KL. -/
theorem klDiv_compProd_le_add_lintegral_bound (μ ν : Measure α) (κ η : Kernel α β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ] [IsMarkovKernel η]
    (c : α → ℝ≥0∞) (hc : ∀ᵐ a ∂μ, klDiv (κ a) (η a) ≤ c a) :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ klDiv μ ν + ∫⁻ a, c a ∂μ := by
  rw [klDiv_compProd_eq_add_lintegral']
  exact add_le_add_right (lintegral_mono_ae hc) _

/-- A common measurable processing map and an integrable pointwise cost bound give
finite output divergence and a bound in ordinary real numbers. -/
theorem klDiv_map_compProd_le_add_integral {γ : Type*} [MeasurableSpace γ]
    (μ ν : Measure α) (κ η : Kernel α β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsMarkovKernel κ] [IsMarkovKernel η] (hμν : klDiv μ ν ≠ ∞)
    {f : α × β → γ} (hf : Measurable f) {c : α → ℝ} (hc : Integrable c μ)
    (hc_nonneg : 0 ≤ᵐ[μ] c) (hcost : ∀ᵐ a ∂μ, klDiv (κ a) (η a) ≤ ENNReal.ofReal (c a)) :
    klDiv ((μ ⊗ₘ κ).map f) ((ν ⊗ₘ η).map f) ≠ ∞ ∧
      (klDiv ((μ ⊗ₘ κ).map f) ((ν ⊗ₘ η).map f)).toReal ≤
        (klDiv μ ν).toReal + ∫ a, c a ∂μ := by
  have hbound : klDiv ((μ ⊗ₘ κ).map f) ((ν ⊗ₘ η).map f) ≤
      klDiv μ ν + ENNReal.ofReal (∫ a, c a ∂μ) := calc
    _ ≤ klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) := klDiv_map_le _ _ hf
    _ ≤ klDiv μ ν + ENNReal.ofReal (∫ a, c a ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hc hc_nonneg]
      exact klDiv_compProd_le_add_lintegral_bound μ ν κ η _ hcost
  have hfinite : klDiv μ ν + ENNReal.ofReal (∫ a, c a ∂μ) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hμν, ENNReal.ofReal_ne_top⟩
  refine ⟨ne_top_of_le_ne_top hfinite hbound, ?_⟩
  have hreal := ENNReal.toReal_mono hfinite hbound
  rwa [ENNReal.toReal_add hμν ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hc_nonneg)] at hreal

/-- On a finite measurable carrier, the conditional integral is a weighted sum. -/
theorem klDiv_compProd_eq_add_sum (μ ν : Measure α) [Fintype α] [MeasurableSingletonClass α]
    (κ η : Kernel α β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ]
    [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∑ a, μ {a} * klDiv (κ a) (η a) := by
  rw [klDiv_compProd_eq_add_lintegral', lintegral_fintype]
  simp only [mul_comm]

end ConditionalKL

end Networks.Heat
