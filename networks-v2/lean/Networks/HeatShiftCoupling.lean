import Networks.HeatShiftChain
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Lift the reference law through the coupling's conditional kernel, then apply
relative-entropy data processing to the two output kernels. -/

noncomputable section

namespace Networks.Heat

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

private theorem comp_comap_measure {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel β γ) (τ : Measure α) {f : α → β} (hf : Measurable f) :
    κ.comap f hf ∘ₘ τ = κ ∘ₘ τ.map f := by
  rw [← Measure.deterministic_comp_eq_map hf, Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap]

/-- The output cost of moving along a coupling consists of the cost of replacing
its first marginal and the mean cost of changing the output kernel. -/
theorem klDiv_kernel_coupling_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    [MeasurableSpace.CountableOrCountablyGenerated (α × β) γ]
    (τ : Measure (α × β)) (ν : Measure α) [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    (κ : Kernel β γ) (η : Kernel α γ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (κ ∘ₘ τ.snd) (η ∘ₘ ν) ≤ klDiv τ.fst ν + ∫⁻ w, klDiv (κ w.2) (η w.1) ∂τ := by
  let ν' := ν ⊗ₘ τ.condKernel
  let κ' : Kernel (α × β) γ := κ.comap Prod.snd measurable_snd
  let η' : Kernel (α × β) γ := η.comap Prod.fst measurable_fst
  have hτ : τ.fst ⊗ₘ τ.condKernel = τ := τ.disintegrate τ.condKernel
  have hν' : ν'.fst = ν := Measure.fst_compProd _ _
  have hk : κ' ∘ₘ τ = κ ∘ₘ τ.snd := comp_comap_measure κ τ measurable_snd
  have he : η' ∘ₘ ν' = η ∘ₘ ν := by
    change (η.comap Prod.fst measurable_fst) ∘ₘ ν' = _
    rw [comp_comap_measure η ν' measurable_fst]
    change η ∘ₘ ν'.fst = η ∘ₘ ν
    rw [hν']
  have hD : klDiv τ ν' = klDiv τ.fst ν := by
    calc
      _ = klDiv (τ.fst ⊗ₘ τ.condKernel) ν' := congrArg (fun μ => klDiv μ ν') hτ.symm
      _ = _ := klDiv_compProd_left τ.fst ν τ.condKernel
  calc
    klDiv (κ ∘ₘ τ.snd) (η ∘ₘ ν) =
        klDiv ((τ ⊗ₘ κ').map Prod.snd) ((ν' ⊗ₘ η').map Prod.snd) := by
      change _ = klDiv (τ ⊗ₘ κ').snd (ν' ⊗ₘ η').snd
      rw [Measure.snd_compProd, Measure.snd_compProd, hk, he]
    _ ≤ klDiv τ ν' + ∫⁻ w, klDiv (κ' w) (η' w) ∂τ := by
      rw [← klDiv_compProd_eq_add_lintegral']
      exact klDiv_map_le _ _ measurable_snd
    _ = _ := by rw [hD]; rfl

end Networks.Heat
