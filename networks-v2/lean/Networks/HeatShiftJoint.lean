import Networks.HeatShiftKernel
import Letters.ListIndex

/-! Independent smoothing of one coordinate of a joint observation. -/

noncomputable section

namespace Networks.Heat

open MeasureTheory ProbabilityTheory InformationTheory
open Letters.Channel (Space)
open scoped ENNReal

variable {n : ℕ}

/-- Independent smoothing of the first component, retaining the second. -/
def smoothFirst {β : Type*} [MeasurableSpace β] (Γ : Measure (Space n))
    (J : Measure (Space n × β)) : Measure (Space n × β) :=
  (addNoiseKernel Γ ∥ₖ Kernel.id) ∘ₘ J

instance {β : Type*} [MeasurableSpace β] (Γ : Measure (Space n)) (J : Measure (Space n × β))
    [IsProbabilityMeasure Γ] [IsProbabilityMeasure J] : IsProbabilityMeasure (smoothFirst Γ J) := by
  unfold smoothFirst
  infer_instance

theorem smoothFirst_eq_map_prod {β : Type*} [MeasurableSpace β]
    (Γ : Measure (Space n)) [IsFiniteMeasure Γ] (J : Measure (Space n × β)) :
    smoothFirst Γ J = (J.prod Γ).map (fun p => (p.1.1 + p.2, p.1.2)) := by
  let F : (Space n × β) × Space n → Space n × β := fun p => (p.1.1 + p.2, p.1.2)
  have hF : Measurable F := by unfold F; fun_prop
  have : IsSFiniteKernel (addNoiseKernel Γ) := by
    unfold addNoiseKernel
    infer_instance
  ext s hs
  change ((addNoiseKernel Γ ∥ₖ Kernel.id) ∘ₘ J) s = ((J.prod Γ).map F) s
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hF hs,
    Measure.prod_apply (hF hs)]
  apply lintegral_congr
  intro p
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_dirac, addNoiseKernel_apply,
    Measure.map_map measurable_prodMk_right (by fun_prop), Measure.map_apply (by fun_prop) hs]
  rfl

@[simp] theorem smoothFirst_fst {β : Type*} [MeasurableSpace β]
    (Γ : Measure (Space n)) [IsProbabilityMeasure Γ] (J : Measure (Space n × β))
    [IsFiniteMeasure J] : (smoothFirst Γ J).fst = addNoise Γ J.fst := by
  rw [smoothFirst_eq_map_prod, addNoise_eq_map_prod]
  change ((J.prod Γ).map (fun p => (p.1.1 + p.2, p.1.2))).map Prod.fst = _
  rw [Measure.map_map measurable_fst (by fun_prop)]
  have he := Measure.map_prod_map J Γ (measurable_fst : Measurable (Prod.fst : Space n × β → Space n))
    (measurable_id : Measurable (id : Space n → Space n))
  rw [Measure.map_id] at he
  change _ = ((J.map Prod.fst).prod Γ).map (fun p => p.1 + p.2)
  rw [he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

@[simp] theorem smoothFirst_snd {β : Type*} [MeasurableSpace β]
    (Γ : Measure (Space n)) [IsProbabilityMeasure Γ] (J : Measure (Space n × β)) :
    (smoothFirst Γ J).snd = J.snd := by
  rw [smoothFirst_eq_map_prod]
  change ((J.prod Γ).map (fun p => (p.1.1 + p.2, p.1.2))).map Prod.snd = _
  rw [Measure.map_map measurable_snd (by fun_prop)]
  change (J.prod Γ).map (Prod.snd ∘ Prod.fst) = J.map Prod.snd
  rw [← Measure.map_map measurable_snd measurable_fst, measurePreserving_fst.map_eq]

theorem smoothFirst_product {β : Type*} [MeasurableSpace β] (Γ μ : Measure (Space n))
    (ν : Measure β) [IsProbabilityMeasure Γ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    smoothFirst Γ (μ.prod ν) = (addNoise Γ μ).prod ν := by
  unfold smoothFirst addNoise
  exact Measure.prod_comp_left.symm

/-- Adding independent noise to the first coordinate also adds that noise to
its sum with the second coordinate. -/
theorem smoothFirst_add (Γ : Measure (Space n)) [IsFiniteMeasure Γ]
    (J : Measure (Space n × Space n)) [IsFiniteMeasure J] :
    (smoothFirst Γ J).map (fun p => p.1 + p.2) =
      addNoise Γ (J.map (fun p => p.1 + p.2)) := by
  let addPair : Space n × Space n → Space n := fun p => p.1 + p.2
  have ha : Measurable addPair := by unfold addPair; fun_prop
  change (smoothFirst Γ J).map addPair = addNoise Γ (J.map addPair)
  rw [smoothFirst_eq_map_prod, addNoise_eq_map_prod, Measure.map_map ha (by fun_prop)]
  have he := Measure.map_prod_map J Γ ha (measurable_id : Measurable (id : Space n → Space n))
  rw [Measure.map_id] at he
  rw [he, Measure.map_map ha (ha.prodMap measurable_id)]
  congr 1
  funext p
  change (p.1.1 + p.2) + p.1.2 = (p.1.1 + p.1.2) + p.2
  abel

private theorem klDiv_map_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν := by
  apply le_antisymm (klDiv_map_le μ ν measurable_swap)
  have h := klDiv_map_le (μ.map Prod.swap) (ν.map Prod.swap) measurable_swap
  rw [Measure.map_map measurable_swap measurable_swap, Measure.map_map measurable_swap measurable_swap,
    show Prod.swap ∘ Prod.swap = (id : α × β → α × β) from rfl, Measure.map_id, Measure.map_id] at h
  exact h

/-- Divergence from a product reference is the sum of the two marginal costs
and the mutual information between the two coordinates. -/
theorem klDiv_pair_product {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    (J : Measure (α × β)) (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv J (μ.prod ν) = klDiv J.fst μ + klDiv J.snd ν + klDiv J (J.fst.prod J.snd) := by
  have hfst : (J.map Prod.swap).fst = J.snd := by
    change (J.map Prod.swap).map Prod.fst = _
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have h := Letters.ListIndex.chain (J.map Prod.swap) ν J.fst
  unfold Letters.ListIndex.info at h
  rw [hfst, ← Measure.prod_swap (μ := J.fst) (ν := ν),
    ← Measure.prod_swap (μ := J.fst) (ν := J.snd),
    klDiv_map_swap, klDiv_map_swap] at h
  rw [Letters.ListIndex.chain, Letters.ListIndex.info, h, add_assoc]

/-- Smoothing the first coordinate of the experiment cannot increase its mutual
information with the second coordinate. -/
theorem klDiv_smoothFirst_prod_le {β : Type*} [MeasurableSpace β] (Γ : Measure (Space n))
    (J : Measure (Space n × β)) [IsProbabilityMeasure Γ] [IsProbabilityMeasure J] :
    klDiv (smoothFirst Γ J) ((smoothFirst Γ J).fst.prod (smoothFirst Γ J).snd) ≤
      klDiv J (J.fst.prod J.snd) := by
  have h := klDiv_comp_right_le J (J.fst.prod J.snd) (addNoiseKernel Γ ∥ₖ Kernel.id)
  change klDiv (smoothFirst Γ J) (smoothFirst Γ (J.fst.prod J.snd)) ≤ _ at h
  simpa only [smoothFirst_product, smoothFirst_fst, smoothFirst_snd] using h

/-- The joint cost of a new smoothed first coordinate is controlled by its
marginal cost, the second marginal cost, and the original mutual information. -/
theorem klDiv_smoothFirst_reference_le {β : Type*} [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] (Γ μ : Measure (Space n)) (ν : Measure β) (J : Measure (Space n × β))
    [IsProbabilityMeasure Γ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure J] :
    klDiv (smoothFirst Γ J) (μ.prod ν) ≤ klDiv (addNoise Γ J.fst) μ + klDiv J.snd ν +
      klDiv J (J.fst.prod J.snd) := by
  rw [klDiv_pair_product, smoothFirst_fst, smoothFirst_snd]
  simpa only [smoothFirst_fst, smoothFirst_snd] using
    add_le_add_right (klDiv_smoothFirst_prod_le Γ J) (klDiv (addNoise Γ J.fst) μ + klDiv J.snd ν)

end Networks.Heat
