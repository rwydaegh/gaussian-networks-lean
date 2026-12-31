import Networks.AccountingKL

/-!
For a cut of conditionally independent observations the sum of the
individual informations equals the joint information plus their total
correlation. All quantities here are in nats for the whole block.
-/

noncomputable section

namespace Networks.Accounting.KL

open Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Classical

variable {Ω B E F : Type} [MeasurableSpace Ω] [MeasurableSpace B]
  [MeasurableSpace E] [MeasurableSpace F]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → B} {V : Ω → E} {W : Ω → F}

/-- Deterministic processing of the second observation. -/
theorem info_map_le (hU : Measurable U) (hV : Measurable V) {f : E → F} (hf : Measurable f) :
    info μ U (f ∘ V) ≤ info μ U V := by
  let g := Prod.map (id : B → B) f
  have hg : Measurable g := measurable_id.prodMap hf
  have hk := klDiv_map_le (μ.map fun w => (U w, V w)) ((μ.map U).prod (μ.map V)) hg
  unfold g at hk
  rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, Measure.map_map hf hV,
    Measure.map_map hg (hU.prodMk hV)] at hk
  exact hk

variable [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace E] [Nonempty E]

/-- Chain rule with the common conditional term on both sides. -/
theorem info_regroup (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    info μ U (fun w => (W w, V w)) + info μ W V =
      info μ U W + info μ (fun w => (W w, U w)) V := by
  rw [info_chain hU hV hW, info_comm (hW.prodMk hU) hV, info_chain hV hU hW,
    conditionalInfo_comm hU hV hW, info_comm hW hV]
  ac_rfl

variable {ι : Type} [Fintype ι] {Y : Ω → ι → E}

omit [Fintype ι] [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace E] [Nonempty E] in
theorem info_insert (hU : Measurable U) (hY : Measurable Y) (S : Set ι) (i : ι) :
    info μ U (fun w => pick (insert i S) (Y w)) =
      info μ U (fun w => (pick S (Y w), Y w i)) := by
  let f : (↥(insert i S) → E) → (S → E) × E :=
    fun z => (fun j => z ⟨j, Set.mem_insert_of_mem _ j.property⟩, z ⟨i, by simp⟩)
  let g : (S → E) × E → (↥(insert i S) → E) :=
    fun z j => if h : j.val = i then z.2 else z.1 ⟨j, j.property.resolve_left h⟩
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro j
    by_cases h : j.val = i <;> simp [g, h] <;> fun_prop
  have hvg : g ∘ (fun w => (pick S (Y w), Y w i)) = fun w => pick (insert i S) (Y w) := by
    funext w j
    by_cases h : j.val = i <;> simp [g, h, pick]
  refine le_antisymm ?_ (info_map_le μ hU ((measurable_pick _).comp hY) hf)
  rw [← hvg]
  exact info_map_le μ hU (((measurable_pick S).comp hY).prodMk ((measurable_pi_apply i).comp hY)) hg

omit [StandardBorelSpace B] [Nonempty B] in
theorem tc_insert (hY : Measurable Y) {S : Set ι} {i : ι} (hi : i ∉ S) :
    tc (μ.map Y) (insert i S) = tc (μ.map Y) S + info μ (fun w => pick S (Y w)) (fun w => Y w i) := by
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hd : Disjoint S {i} := by simp [hi]
  rw [show insert i S = S ∪ {i} by simp, tc_decomp _ hd, tc_singleton, add_zero]
  let g : E → ({i} : Set ι) → E := fun x _ => x
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_id
  have he : (fun w => pick {i} (Y w)) = g ∘ (fun w => Y w i) := by
    funext w j
    simp [g, pick, Set.mem_singleton_iff.mp j.property]
  have hw : info (μ.map Y) (pick S) (pick {i}) =
      info μ (fun w => pick S (Y w)) (fun w => pick {i} (Y w)) := by
    unfold info
    rw [Measure.map_map ((measurable_pick S).prodMk (measurable_pick {i})) hY,
      Measure.map_map (measurable_pick _) hY, Measure.map_map (measurable_pick _) hY]
    rfl
  rw [hw]
  apply congrArg (tc (μ.map Y) S + ·)
  apply le_antisymm
  · rw [he]
    exact info_map_le μ ((measurable_pick S).comp hY) ((measurable_pi_apply i).comp hY) hg
  · exact info_map_le μ ((measurable_pick S).comp hY) ((measurable_pick {i}).comp hY)
      (measurable_pi_apply (⟨i, by simp⟩ : ({i} : Set ι)))

/-- The hypothesis says that other outputs at this cut add no information
about a new output once U is given. It follows when the latter output is
generated from U and fresh independent noise. -/
theorem cut_identity (hU : Measurable U) (hY : Measurable Y) (X : Set ι)
    (hadd : ∀ S : Set ι, S ⊆ X → ∀ i ∈ X, i ∉ S →
      info μ (fun w => (pick S (Y w), U w)) (fun w => Y w i) =
        info μ U (fun w => Y w i)) :
    info μ U (fun w => pick X (Y w)) + tc (μ.map Y) X =
      ∑ i, if i ∈ X then info μ U (fun w => Y w i) else 0 := by
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let F : Set ι → ℝ≥0∞ := fun S => ∑ i, if i ∈ S then info μ U (fun w => Y w i) else 0
  refine Set.Finite.induction_on_subset (motive := fun S _ =>
    info μ U (fun w => pick S (Y w)) + tc (μ.map Y) S = F S) X (Set.toFinite _) ?_ ?_
  · let c : (∅ : Set ι) → E := fun i => False.elim i.property
    have he : (fun w => pick (∅ : Set ι) (Y w)) = fun _ => c := by
      funext w i
      exact False.elim i.property
    have hi := (indepFun_const_right (μ := μ) U c).map_prod_eq_prod_map_map
      hU.aemeasurable aemeasurable_const
    rw [he, info, hi, klDiv_self, tc_empty]
    simp [F]
  · intro i S hiX hSX hi ih
    have hc := info_regroup μ hU ((measurable_pi_apply i).comp hY) ((measurable_pick S).comp hY)
    simp only [Function.comp_def] at hc
    have hs : F (insert i S) = F S + info μ U (fun w => Y w i) := by
      unfold F
      let f := fun j => info μ U (fun w => Y w j)
      have hd : (∑ j, if i = j then f j else 0) = f i := by simp
      change _ = _ + f i
      rw [← hd, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : i = j
      · subst j
        simp [hi, f]
      · simp [hj, Ne.symm hj]
    rw [info_insert μ hU hY, tc_insert μ hY hi, hs, ← ih]
    rw [hadd S hSX i hiX hi] at hc
    rw [add_comm (tc (μ.map Y) S), ← add_assoc, hc]
    ac_rfl

/-- Convert the block KL identity to the per-use profile used in the two
cut bounds. Finiteness of the joint information follows from the individual
bounds, even when the observation alphabets are continuous. -/
theorem cut_bound (hU : Measurable U) (hY : Measurable Y) [IsProbabilityMeasure (μ.map Y)]
    (X : Set ι) (hadd : ∀ S : Set ι, S ⊆ X → ∀ i ∈ X, i ∉ S →
      info μ (fun w => (pick S (Y w), U w)) (fun w => Y w i) =
        info μ U (fun w => Y w i))
    (q : ι → ℝ) {n : ℝ} (hn : 0 < n)
    (hf : klDiv (μ.map Y) (product (μ.map Y)) ≠ ∞)
    (hmarg : ∀ i ∈ X, let I := info μ U (fun w => Y w i); I ≠ ∞ ∧ I.toReal / n = q i) :
    info μ U (fun w => pick X (Y w)) ≠ ∞ ∧
    (info μ U (fun w => pick X (Y w))).toReal / n = (profile (μ.map Y) q hn hf).H X := by
  let z := fun i => if i ∈ X then info μ U (fun w => Y w i) else 0
  have hz : ∀ i ∈ Finset.univ, z i ≠ ∞ := by
    intro i _
    by_cases hi : i ∈ X
    · simpa only [z, ite_eq_left hi] using (hmarg i hi).1
    · simp [z, hi]
  have h := cut_identity μ hU hY X hadd
  have hfin := ENNReal.sum_ne_top.mpr hz
  change _ = ∑ i, z i at h
  rw [← h, ENNReal.add_ne_top] at hfin
  refine ⟨hfin.1, ?_⟩
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hfin.1 hfin.2, ENNReal.toReal_sum hz] at ht
  rw [profile_H, rate, eq_sub_iff_add_eq, ← add_div, ht, Finset.sum_div]
  unfold Profile.marginalSum
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ X
  · simpa only [z, ite_eq_left hi] using (hmarg i hi).2
  · simp [z, hi]

end Networks.Accounting.KL
