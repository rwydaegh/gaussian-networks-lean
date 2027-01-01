import Networks.CoreModel
import Letters.ListIndex

/-!
Relative entropy against a product reference splits into total correlation
and the marginal relative entropies. Replace one reference at a time by the
corresponding marginal. This avoids subtraction even for infinite costs.
-/

noncomputable section

namespace Networks.Heat

open MeasureTheory InformationTheory
open scoped Classical

namespace SplitKL

variable {ι E : Type} [MeasurableSpace E]

private def separate (i : ι) (x : ι → E) : E × ({j // j ≠ i} → E) :=
  (x i, fun j => x j)

private theorem measurable_separate (i : ι) :
    Measurable (separate (E := E) i) :=
  (measurable_pi_apply i).prodMk (Measurable.of_eval fun j => measurable_pi_apply j.val)

variable [Fintype ι] (μ : Measure (ι → E)) [IsProbabilityMeasure μ]
  (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)]

private theorem pick_pi (p : ι → Prop) [DecidablePred p] (i : Subtype p) :
    (Measure.pi ν).map (fun x => (x i, fun j : {j // ¬p j} => x j)) =
      (ν i).prod (Measure.pi fun j : {j // ¬p j} => ν j) := by
  have hs := measurePreserving_piEquivPiSubtypeProd ν p
  have he := measurePreserving_eval (fun j : Subtype p => ν j) i
  have hr := MeasurePreserving.id (Measure.pi fun j : {j // ¬p j} => ν j)
  exact ((he.prod hr).comp hs).map_eq

private theorem separate_pi (i : ι) :
    (Measure.pi ν).map (separate i) =
      (ν i).prod (Measure.pi fun j : {j // j ≠ i} => ν j) :=
  pick_pi ν (fun j => j = i) ⟨i, rfl⟩

private theorem separate_kl (i : ι) :
    klDiv μ (Measure.pi ν) = klDiv (μ.map (separate i))
      ((ν i).prod (Measure.pi fun j : {j // j ≠ i} => ν j)) := by
  let g : E × ({j // j ≠ i} → E) → ι → E :=
    fun y j => if h : j = i then y.1 else y.2 ⟨j,h⟩
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i <;> simp only [g, h, ↓reduceDIte] <;> fun_prop
  have hgs : g ∘ separate i = id := by
    funext x j
    by_cases h : j = i <;> simp [g, separate, h]
  rw [← separate_pi ν i]
  refine le_antisymm ?_ (klDiv_map_le _ _ (measurable_separate i))
  have hp := klDiv_map_le (μ.map (separate i)) ((Measure.pi ν).map (separate i)) hg
  rw [Measure.map_map hg (measurable_separate i), Measure.map_map hg (measurable_separate i),
    hgs, Measure.map_id, Measure.map_id] at hp
  exact hp

variable [StandardBorelSpace E] [Nonempty E]

/-- Only the reference at coordinate i changes. The conditional law of
the other coordinates can be dependent under μ. -/
private theorem replace_one (ρ : ι → Measure E) [∀ i, IsProbabilityMeasure (ρ i)]
    (i : ι) (hi : ρ i = μ.map (Function.eval i)) (hrest : ∀ j, j ≠ i → ρ j = ν j) :
    klDiv μ (Measure.pi ν) =
      klDiv (μ.map (Function.eval i)) (ν i) + klDiv μ (Measure.pi ρ) := by
  let J := μ.map (separate i)
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (measurable_separate i).aemeasurable).mpr inferInstance
  have hf : J.fst = μ.map (Function.eval i) := by
    unfold J
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_separate i)]
    rfl
  have hr : (fun j : {j // j ≠ i} => ρ j) = fun j => ν j.val :=
    funext fun j => hrest j j.property
  have h := Letters.ListIndex.chain J (ν i) (Measure.pi fun j : {j // j ≠ i} => ν j)
  rw [Letters.ListIndex.info, hf] at h
  rw [separate_kl μ ν i, separate_kl μ ρ i, hi, hr]
  exact h

theorem split_sum (s : Finset ι) :
    klDiv μ (Measure.pi fun i => if i ∈ s then ν i else μ.map (Function.eval i)) =
      ScalarIC.totalCorrelation μ + ∑ i ∈ s, klDiv (μ.map (Function.eval i)) (ν i) := by
  let ref (t : Finset ι) (i : ι) := if i ∈ t then ν i else μ.map (Function.eval i)
  have hp (t : Finset ι) (i : ι) : IsProbabilityMeasure (ref t i) := by
    unfold ref
    split
    · infer_instance
    · exact (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply i).aemeasurable).mpr inferInstance
  induction s using Finset.induction_on with
  | empty => simp [ScalarIC.totalCorrelation]
  | @insert i s hi ih =>
    have hs := replace_one μ (ref (insert i s)) (ref s) i (by simp [ref, hi])
      (fun j hj => by simp [ref, hj])
    change klDiv μ (Measure.pi (ref (insert i s))) = _
    change klDiv μ (Measure.pi (ref s)) = _ at ih
    rw [hs, ih, Finset.sum_insert hi, show ref (insert i s) i = ν i by simp [ref]]
    ac_rfl

end SplitKL

/-- Tensorization of KL divergence for an arbitrary product reference.
All quantities are extended nonnegative reals. -/
theorem klDiv_pi_eq_totalCorrelation_add_sum {ι E : Type} [Fintype ι]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (μ : Measure (ι → E)) [IsProbabilityMeasure μ]
    (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv μ (Measure.pi ν) = ScalarIC.totalCorrelation μ +
      ∑ i, klDiv (μ.map (Function.eval i)) (ν i) := by
  simpa only [Finset.mem_univ, ↓reduceIte] using SplitKL.split_sum μ ν Finset.univ

end Networks.Heat
