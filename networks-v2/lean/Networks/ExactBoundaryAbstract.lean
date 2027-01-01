import Networks.ExactBoundaryTC
import Networks.AccountingCut

/-! Accounting for a cut with one extra branch coordinate. -/

noncomputable section

namespace Networks.Exact.Phys

open Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory Accounting
open scoped ENNReal Classical

section CutIdentity

variable {Ω U E ι : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace E]
  [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace E] [Nonempty E] [Fintype ι]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {u : Ω → U} {Y : Ω → ι → E}


/-- Finiteness of the marginal cut informations suffices for the real-valued
identity on the cut, independently of total correlation at other coordinates. -/
theorem finite_cut_identity (hu : Measurable u) (hY : Measurable Y) (X : Set ι)
    (hfresh : ∀ S : Set ι, S ⊆ X → ∀ i ∈ X, i ∉ S →
      info μ (fun w => (KL.pick S (Y w), u w)) (fun w => Y w i) =
        info μ u (fun w => Y w i))
    (q : ι → ℝ) (n : ℝ)
    (hmarg : ∀ i ∈ X, let I := info μ u (fun w => Y w i); I ≠ ∞ ∧ I.toReal / n = q i) :
    let I := info μ u (fun w => KL.pick X (Y w))
    I ≠ ∞ ∧ KL.tc (μ.map Y) X ≠ ∞ ∧
      I.toReal / n + KL.rate (μ.map Y) n X = Profile.marginalSum q X := by
  let z := fun i => if i ∈ X then info μ u (fun w => Y w i) else 0
  have hz : ∀ i ∈ Finset.univ, z i ≠ ∞ := by
    intro i _
    by_cases hi : i ∈ X
    · simpa only [z, ite_eq_left hi] using (hmarg i hi).1
    · simp [z, hi]
  have h := KL.cut_identity μ hu hY X hfresh
  change _ = ∑ i, z i at h
  have hfin := ENNReal.sum_ne_top.mpr hz
  rw [← h, ENNReal.add_ne_top] at hfin
  refine ⟨hfin.1, hfin.2, ?_⟩
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hfin.1 hfin.2, ENNReal.toReal_sum hz] at ht
  rw [KL.rate, ← add_div, ht, Finset.sum_div]
  unfold Profile.marginalSum
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ X
  · simpa only [z, ite_eq_left hi] using (hmarg i hi).2
  · simp [z, hi]

end CutIdentity

section Branch

variable {Ω U E ι : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace E]
  [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace E] [Nonempty E] [Fintype ι]

omit [StandardBorelSpace E] [Nonempty E] in
/-- Selection of the non-branch coordinates reindexes total correlation. -/
theorem branch_tc_restrict (ν : Measure (Option ι → E)) [IsProbabilityMeasure ν]
    (X : Set ι) :
    KL.tc (ν.map (fun x i => x (some i))) X = KL.tc ν (some '' X) := by
  let sel : (Option ι → E) → ι → E := fun x i => x (some i)
  have hs : Measurable sel := Measurable.of_eval fun _ => measurable_pi_apply _
  have : IsProbabilityMeasure (ν.map sel) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let f : X → ι := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  let g : X → Option ι := Option.some ∘ f
  have hg : Function.Injective g := Function.Injective.comp (Option.some_injective _) hf
  have h₁ := KL.tc_reindex (ν.map sel) f hf
  have h₂ := KL.tc_reindex ν g hg
  have hm : (ν.map sel).map (fun x i => x (f i)) = ν.map (fun x i => x (g i)) := by
    rw [Measure.map_map (Measurable.of_eval fun _ => measurable_pi_apply _) hs]
    rfl
  rw [hm, h₂] at h₁
  rw [show Set.range f = X by ext i; simp [f]] at h₁
  rw [show Set.range g = some '' X by ext i; simp [g, f]] at h₁
  exact h₁.symm

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {u : Ω → U}
  {Y : Ω → Option ι → E}

/-- The branch contributes its own marginal and can only increase the
total-correlation term in the cut identity. -/
theorem branch_cut_bound (hu : Measurable u) (hY : Measurable Y) (X : Set ι)
    (hfresh : ∀ S : Set (Option ι), S ⊆ insert none (some '' X) →
      ∀ i ∈ insert none (some '' X), i ∉ S →
        info μ (fun w => (KL.pick S (Y w), u w)) (fun w => Y w i) =
          info μ u (fun w => Y w i))
    (q : ι → ℝ) (q₀ n : ℝ) (hn : 0 < n)
    (hmarg : ∀ i ∈ insert none (some '' X),
      let I := info μ u (fun w => Y w i)
      I ≠ ∞ ∧ I.toReal / n = i.elim q₀ q) :
    let I := info μ u (fun w => KL.pick (insert none (some '' X)) (Y w))
    I ≠ ∞ ∧ I.toReal / n ≤ Profile.marginalSum q X + q₀ -
      KL.rate (μ.map (fun w i => Y w (some i))) n X := by
  obtain ⟨hfin, htc, hident⟩ := finite_cut_identity μ hu hY _ hfresh _ n hmarg
  have hq : Profile.marginalSum (fun i : Option ι => i.elim q₀ q) (insert none (some '' X)) =
      q₀ + Profile.marginalSum q X := by
    unfold Profile.marginalSum
    rw [Fintype.sum_option]
    simp
  rw [hq] at hident
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hsub : some '' X ⊆ insert none (some '' X) := Set.subset_insert _ _
  have hs : Measurable (fun x : Option ι → E => fun i => x (some i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hcomp := branch_tc_restrict (μ.map Y) X
  rw [Measure.map_map hs hY] at hcomp
  have hdiv := div_le_div_of_nonneg_right
    (ENNReal.toReal_mono htc (boundary_tc_mono (μ.map Y) hsub)) hn.le
  change KL.rate (μ.map Y) n (some '' X) ≤ KL.rate (μ.map Y) n (insert none (some '' X)) at hdiv
  have hr : KL.rate (μ.map (fun w i => Y w (some i))) n X =
      KL.rate (μ.map Y) n (some '' X) := by
    unfold KL.rate
    rw [← hcomp]
    rfl
  rw [hr]
  exact ⟨hfin, by linarith⟩

end Branch

end Networks.Exact.Phys
