import Networks.RelayFresh

/-! A cut with a side observation retained at every step of its chain rule. -/

noncomputable section

namespace Networks.Accounting.KL

open MeasureTheory ProbabilityTheory InformationTheory Letters.ScoreTest
open scoped ENNReal Classical

variable {Ω M A B E ι : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
  [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace E] [Nonempty E]
  [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M₀ : Ω → M} {A₀ : Ω → A} {U : Ω → B} {Y : Ω → ι → E}

omit [StandardBorelSpace E] [Nonempty E] in
private theorem left_map_le {C : Type} [MeasurableSpace C] {F : Ω → C} {V : Ω → E}
    {f : C → A} (hF : Measurable F) (hV : Measurable V) (hf : Measurable f) :
    info μ (f ∘ F) V ≤ info μ F V := by
  rw [info_comm (hf.comp hF) hV, info_comm hF hV]
  exact info_map_le μ hV hF hf

set_option maxHeartbeats 1500000 in
/-- The extra information in a family of fresh observations after revealing
`A₀` is at most the sum of the individual information increments. -/
theorem side_cut_bound (hM : Measurable M₀) (hA : Measurable A₀) (hY : Measurable Y)
    (X : Set ι) (b : ι → ℝ) (hbase : info μ M₀ A₀ ≠ ∞)
    (hfresh : ∀ S : Set ι, S ⊆ X → ∀ i ∈ X, i ∉ S →
      info μ (fun w => ((A₀ w, pick S (Y w)), M₀ w)) (fun w => Y w i) ≤
        info μ U (fun w => Y w i))
    (hfin : ∀ i ∈ X, info μ U (fun w => Y w i) ≠ ∞)
    (hcap : ∀ i ∈ X, (info μ U (fun w => Y w i)).toReal -
      (info μ A₀ (fun w => Y w i)).toReal ≤ b i) :
    let I := info μ M₀ (fun w => (A₀ w, pick X (Y w)))
    I ≠ ∞ ∧ I.toReal ≤ (info μ M₀ A₀).toReal + ∑ i, if i ∈ X then b i else 0 := by
  let F (S : Set ι) := info μ M₀ (fun w => (A₀ w, pick S (Y w)))
  let C (S : Set ι) := ∑ i, if i ∈ S then b i else 0
  change F X ≠ ∞ ∧ (F X).toReal ≤ (info μ M₀ A₀).toReal + C X
  refine Set.Finite.induction_on_subset (motive := fun S _ =>
    F S ≠ ∞ ∧ (F S).toReal ≤ (info μ M₀ A₀).toReal + C S) X (Set.toFinite _) ?_ ?_
  · let z : (∅ : Set ι) → E := fun i => False.elim i.property
    have he : (fun w => (A₀ w, pick (∅ : Set ι) (Y w))) =
        (fun a => (a, z)) ∘ A₀ := by
      funext w
      exact Prod.ext rfl (funext fun i => False.elim i.property)
    have h := info_map_le μ hM hA (measurable_id.prodMk (measurable_const (a := z)))
    simp only [id_eq] at h
    rw [← he] at h
    exact ⟨ne_top_of_le_ne_top hbase h, by simpa [C] using ENNReal.toReal_mono hbase h⟩
  · intro i S hiX hSX hi ih
    let W := fun w => (A₀ w, pick S (Y w))
    let V := fun w => Y w i
    let W' := fun w => (W w, V w)
    have hW : Measurable W := hA.prodMk ((measurable_pick S).comp hY)
    have hV : Measurable V := (measurable_pi_apply i).comp hY
    have hreg := info_regroup μ hM hV hW
    have hnew := hfresh S hSX i hiX hi
    change info μ (fun w => (W w, M₀ w)) V ≤ info μ U V at hnew
    have hnewf := ne_top_of_le_ne_top (hfin i hiX) hnew
    have hfR := ENNReal.add_ne_top.mpr ⟨ih.1, hnewf⟩
    rw [← hreg] at hfR
    obtain ⟨hfW', hfWV⟩ := ENNReal.add_ne_top.mp hfR
    have hd := left_map_le (μ := μ) (f := Prod.fst) hW hV measurable_fst
    change info μ A₀ V ≤ info μ W V at hd
    have hsub := ENNReal.toReal_mono hfWV hd
    have hplus := ENNReal.toReal_mono (hfin i hiX) hnew
    have hregR := congrArg ENNReal.toReal hreg
    rw [ENNReal.toReal_add hfW' hfWV, ENNReal.toReal_add ih.1 hnewf] at hregR
    let f : ((A × (S → E)) × E) → A × (↥(insert i S : Set ι) → E) :=
      fun z => (z.1.1, fun j => if h : j.val = i then z.2 else z.1.2 ⟨j, j.property.resolve_left h⟩)
    have hf : Measurable f := by
      apply measurable_fst.fst.prodMk
      apply Measurable.of_eval
      intro j
      by_cases hj : j.val = i
      · simpa only [hj, f, dite_true] using
          (measurable_snd : Measurable (Prod.snd : ((A × (S → E)) × E) → E))
      · simpa only [f, dite_eq_right hj, Function.comp_def] using
          ((measurable_pi_apply (⟨j, j.property.resolve_left hj⟩ : S)).comp
            (measurable_fst.snd : Measurable (fun z : ((A × (S → E)) × E) => z.1.2)))
    have hrepr : f ∘ W' = fun w => (A₀ w, pick (insert i S) (Y w)) := by
      funext w
      refine Prod.ext rfl (funext fun j => ?_)
      by_cases hj : j.val = i <;> simp [f, W', W, V, pick, hj]
    have hle := info_map_le μ hM (hW.prodMk hV) hf
    change info μ M₀ (f ∘ W') ≤ info μ M₀ W' at hle
    rw [hrepr] at hle
    have hCL : C (insert i S) = C S + b i := by
      have hd : (∑ j, if i = j then b j else 0) = b i := by simp
      unfold C
      rw [← hd, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : i = j
      · subst j
        simp [hi]
      · simp [hj, Ne.symm hj]
    refine ⟨ne_top_of_le_ne_top hfW' hle, ?_⟩
    have hleR := ENNReal.toReal_mono hfW' hle
    rw [hCL]
    have hcap' := hcap i hiX
    change (info μ U V).toReal - (info μ A₀ V).toReal ≤ b i at hcap'
    have hiR := ih.2
    change (info μ M₀ W).toReal ≤ _ at hiR
    change (F (insert i S)).toReal ≤ (info μ M₀ W').toReal at hleR
    linarith only [hleR, hregR, hplus, hsub, hcap', hiR]

end Networks.Accounting.KL
