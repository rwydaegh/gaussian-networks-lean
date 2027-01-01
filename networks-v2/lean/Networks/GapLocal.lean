import Networks.AccountingKL
import Networks.CoreKL

/-! A bounded number of appearances of each sender in receiver neighborhoods
is sufficient for a uniform label charge. -/

noncomputable section

namespace Networks.GapLocal

open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal

/-- For a supermodular set cost, a family with bounded coordinate
multiplicity pays at most that multiple of the full cost. -/
theorem sum_le_of_multiplicity {ι R : Type} [Fintype R]
    (f : Finset ι → ℝ) (h0 : f ∅ = 0) (hmono : Monotone f)
    (hsuper : ∀ s t, f s + f t ≤ f (s ∪ t) + f (s ∩ t))
    (s : Finset ι) (D : ℕ) (S : R → Finset ι) (hsub : ∀ r, S r ⊆ s)
    (hcount : ∀ x, (Finset.univ.filter fun r => x ∈ S r).card ≤ D) :
    ∑ r, f (S r) ≤ (D : ℝ) * f s := by
  induction s using Finset.induction_on generalizing S with
  | empty =>
    have he (r : R) : S r = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hr => Finset.notMem_empty _ (hsub r hr)
    simp [he, h0]
  | @insert x s hx ih =>
    let S' := fun r => (S r).erase x
    have hs (r : R) : S' r ⊆ s := by
      intro y hy
      obtain ⟨hyx,hy⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (hsub r hy)).resolve_left hyx
    have hcnt (y : ι) : (Finset.univ.filter fun r => y ∈ S' r).card ≤ D :=
      (Finset.card_le_card (fun r hr => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_erase.mp (Finset.mem_filter.mp hr).2).2⟩)).trans (hcount y)
    have hi := ih S' hs hcnt
    let b := f (insert x s) - f s
    have hb : 0 ≤ b := sub_nonneg.mpr (hmono (Finset.subset_insert x s))
    have hp (r : R) : f (S r) ≤ f (S' r) + (if x ∈ S r then b else 0) := by
      split_ifs with hr
      · have hu : S r ∪ s = insert x s := by
          ext y
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (hy | hy)
            · exact Finset.mem_insert.mp (hsub r hy)
            · exact Or.inr hy
          · rintro (rfl | hy)
            · exact Or.inl hr
            · exact Or.inr hy
        have hn : S r ∩ s = S' r := by
          ext y
          simp only [S', Finset.mem_inter, Finset.mem_erase]
          constructor
          · intro hy
            exact ⟨fun h => hx (h ▸ hy.2),hy.1⟩
          · intro hy
            exact ⟨hy.2, (Finset.mem_insert.mp (hsub r hy.2)).resolve_left hy.1⟩
        have h := hsuper (S r) s
        rw [hu, hn] at h
        unfold b
        linarith only [h]
      · change f (S r) ≤ f ((S r).erase x) + 0
        rw [Finset.erase_eq_of_notMem hr, add_zero]
    have hf := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hp r)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hf
    have hc : ((Finset.univ.filter fun r => x ∈ S r).card : ℝ) ≤ D := by exact_mod_cast hcount x
    have hd := mul_le_mul_of_nonneg_right hc hb
    unfold b at hd
    linarith only [hf, hi, hd]

section TotalCorrelation

open Networks.Accounting.KL

variable {ι L : Type} [Fintype ι] [MeasurableSpace L]
  (μ : Measure (ι → L)) [IsProbabilityMeasure μ]

theorem tc_mono {X Y : Set ι} (h : X ⊆ Y) : tc μ X ≤ tc μ Y := by
  let f : (Y → L) → (X → L) := fun y i => y ⟨i, h i.property⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hh := klDiv_map_le (μ.map (pick Y)) ((product μ).map (pick Y)) hf
  rwa [Measure.map_map hf (measurable_pick Y), Measure.map_map hf (measurable_pick Y)] at hh

theorem tc_univ : tc μ Set.univ = ScalarIC.totalCorrelation μ := by
  apply le_antisymm
  · exact klDiv_map_le μ (product μ) (measurable_pick Set.univ)
  · let restore : (↥(Set.univ : Set ι) → L) → ι → L := fun y i => y ⟨i, Set.mem_univ _⟩
    have hm : Measurable restore := Measurable.of_eval fun _ => measurable_pi_apply _
    have hk := klDiv_map_le (μ.map (pick Set.univ)) ((product μ).map (pick Set.univ)) hm
    simpa [Measure.map_map hm (measurable_pick Set.univ), show restore ∘ pick Set.univ = id from rfl,
      tc, ScalarIC.totalCorrelation, product] using hk

variable [StandardBorelSpace L] [Nonempty L]

/-- The total correlation on local neighborhoods, in ordinary nats. -/
theorem tc_sum_le {R : Type} [Fintype R] (S : R → Finset ι) (D : ℕ)
    (hcount : ∀ x, (Finset.univ.filter fun r => x ∈ S r).card ≤ D)
    (hf : ScalarIC.totalCorrelation μ ≠ ∞) :
    ∑ r, (tc μ (S r : Set ι)).toReal ≤ D * (ScalarIC.totalCorrelation μ).toReal := by
  have h := sum_le_of_multiplicity (fun t : Finset ι => (tc μ (t : Set ι)).toReal)
    (by simp [tc_empty])
    (fun s t hst => ENNReal.toReal_mono (tc_finite μ hf _) (tc_mono μ hst))
    (fun s t => by simpa [rate] using rate_supermod μ (n := 1) zero_lt_one hf (s : Set ι) (t : Set ι))
    Finset.univ D S (fun _ => Finset.subset_univ _) hcount
  simpa [tc_univ] using h

end TotalCorrelation

section LocalChannel

open Letters.Channel Letters.Smoothed Networks.Accounting.KL

variable {ι L : Type} [Fintype ι] [MeasurableSpace L] [StandardBorelSpace L]
    {n : ℕ} (H : ScalarIC ι) (μ : Measure (ι → L)) [IsProbabilityMeasure μ]
    (X : ι → L → Space n)

/-- The selected senders and their corresponding receivers, with their
original gains and power constraints. -/
def restrict (s : Finset ι) : ScalarIC ↥s where
  gain i j := H.gain i j
  power i := H.power i
  power_nonneg i := H.power_nonneg i

omit [MeasurableSpace L] [StandardBorelSpace L] [IsProbabilityMeasure μ] in
private theorem restrict_signal (s : Finset ι) (i : ↥s)
    (hz : ∀ j ∉ s, H.gain i j = 0) (x : ι → Space n) :
    (restrict H s).signal (pick (s : Set ι) x) i = H.signal x i := by
  let f (j : ι) := (H.gain i j : ℝ) • x j
  change (∑ j : ↥s, f j) = ∑ j, f j
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [f, hz j hj])]
  exact Finset.sum_attach s f

omit [MeasurableSpace L] [StandardBorelSpace L] [IsProbabilityMeasure μ] in
private theorem restrict_interference (s : Finset ι) (i : ↥s)
    (hz : ∀ j ∉ s, H.gain i j = 0) (x : ι → Space n) :
    (restrict H s).interference (pick (s : Set ι) x) i = H.interference x i := by
  simp only [ScalarIC.interference, restrict_signal H s i hz]
  rfl

omit [Fintype ι] [StandardBorelSpace L] [IsProbabilityMeasure μ] in
private theorem restrict_average (s : Finset ι) (hX : ∀ i, Measurable (X i))
    (hP : H.average μ X) :
    (restrict H s).average (μ.map (pick (s : Set ι))) (fun j => X j) := by
  intro i
  let f := fun y : ↥s → L => ‖X i (y i)‖ ^ 2
  have hf : Measurable f := ((hX i).comp (measurable_pi_apply i)).norm.pow_const _
  have hm := measurable_pick (E := L) (s : Set ι)
  exact ⟨(integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mpr (hP i).1,
    (integral_map hm.aemeasurable hf.aestronglyMeasurable).trans_le (hP i).2⟩

omit [StandardBorelSpace L] [IsProbabilityMeasure μ] in
private theorem restrict_output (s : Finset ι) (i : ↥s)
    (hz : ∀ j ∉ s, H.gain i j = 0) (hX : ∀ i, Measurable (X i)) :
    (restrict H s).labelOutput (μ.map (pick (s : Set ι))) (fun j => X j) i = H.labelOutput μ X i := by
  let f := fun w : (↥s → L) × Space n =>
    (w.1 i, (restrict H s).signal (ScalarIC.words (fun j => X j) w.1) i + w.2)
  have hW := ScalarIC.measurable_words (fun j : ↥s => hX j)
  have hf : Measurable f :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((((restrict H s).measurable_signal i).comp (hW.comp measurable_fst)).add measurable_snd)
  have hm := measurable_pick (E := L) (s : Set ι)
  change ((μ.map (pick (s : Set ι))).prod (stdGaussian (Space n))).map f = _
  have hprod := Measure.map_prod_map μ (stdGaussian (Space n)) hm (measurable_id (α := Space n))
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map hf (hm.prodMap measurable_id), ScalarIC.labelOutput]
  congr 1
  funext w
  change (w.1 i, (restrict H s).signal (pick (s : Set ι) (ScalarIC.words X w.1)) i + w.2) = _
  rw [restrict_signal H s i hz]
  rfl

omit [StandardBorelSpace L] [IsProbabilityMeasure μ] in
private theorem restrict_score (s : Finset ι) (i : ↥s)
    (hz : ∀ j ∉ s, H.gain i j = 0) (hX : ∀ i, Measurable (X i)) :
    (restrict H s).score ((μ.map (pick (s : Set ι))).map (ScalarIC.words (fun j => X j))) i =
      H.score (μ.map (ScalarIC.words X)) i := by
  have hP := measurable_pick (E := L) (s : Set ι)
  have hW := ScalarIC.measurable_words hX
  have hW' := ScalarIC.measurable_words (fun j : ↥s => hX j)
  unfold ScalarIC.score entropy
  rw [← Letters.GaussianChannel.density_map _ ((restrict H s).measurable_signal i),
    ← Letters.GaussianChannel.density_map _ ((restrict H s).measurable_interference i),
    ← Letters.GaussianChannel.density_map _ (H.measurable_signal i),
    ← Letters.GaussianChannel.density_map _ (H.measurable_interference i),
    Measure.map_map ((restrict H s).measurable_signal i) hW',
    Measure.map_map ((restrict H s).measurable_interference i) hW',
    Measure.map_map (((restrict H s).measurable_signal i).comp hW') hP,
    Measure.map_map (((restrict H s).measurable_interference i).comp hW') hP,
    Measure.map_map (H.measurable_signal i) hW,
    Measure.map_map (H.measurable_interference i) hW]
  have hS : ((fun x => (restrict H s).signal x i) ∘
      ScalarIC.words (fun j : ↥s => X j) ∘ pick (s : Set ι)) =
      ((fun x => H.signal x i) ∘ ScalarIC.words X) := by
    funext w
    exact restrict_signal H s i hz (ScalarIC.words X w)
  have hI : ((fun x => (restrict H s).interference x i) ∘
      ScalarIC.words (fun j : ↥s => X j) ∘ pick (s : Set ι)) =
      ((fun x => H.interference x i) ∘ ScalarIC.words X) := by
    funext w
    exact restrict_interference H s i hz (ScalarIC.words X w)
  rw [Function.comp_assoc, Function.comp_assoc, hS, hI]

private theorem local_info_le_score (s : Finset ι) (i : ↥s)
    (hz : ∀ j ∉ s, H.gain i j = 0) (hX : ∀ i, Measurable (X i))
    (hP : H.average μ X) (hf : ScalarIC.totalCorrelation μ ≠ ∞) :
    (H.info μ X i).toReal ≤ H.score (μ.map (ScalarIC.words X)) i + (tc μ (s : Set ι)).toReal := by
  have he : ScalarIC.totalCorrelation (μ.map (pick (s : Set ι))) = tc μ (s : Set ι) := by
    have h := tc_reindex μ (Subtype.val : ↥(s : Set ι) → ι) Subtype.val_injective
    have hs : Set.range (Subtype.val : ↥(s : Set ι) → ι) = (s : Set ι) := by ext; simp
    rw [hs] at h
    exact h
  have : IsProbabilityMeasure (μ.map (pick (s : Set ι))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pick _).aemeasurable).mpr inferInstance
  have hi := ((restrict H s).info_le_score (μ.map (pick (s : Set ι))) (fun j => hX j)
    (restrict_average H μ X s hX hP) (he ▸ tc_finite μ hf _) i).2
  rw [ScalarIC.info, restrict_output H μ X s i hz hX, ← ScalarIC.info,
    restrict_score H μ X s i hz hX, he] at hi
  exact hi

/-- Convert a word-law entropy price into a label-information price with
uniform overhead. The same label space is used for all senders, as it is
for the entrance labels in the six-relay network. -/
theorem labelPrice [Nonempty L] {C K : ℝ} (h : H.EntropyPrice C K) (hn : 0 < n)
    (S : ι → Finset ι) (hi : ∀ i, i ∈ S i) (hz : ∀ i j, j ∉ S i → H.gain i j = 0)
    (D : ℕ) (hcount : ∀ x, (Finset.univ.filter fun r => x ∈ S r).card ≤ D)
    (hX : ∀ i, Measurable (X i)) (hp : H.average μ X)
    (hf : ScalarIC.totalCorrelation μ ≠ ∞) :
    (∑ i, (H.info μ X i).toReal) ≤ n * C + (K + D) * (ScalarIC.totalCorrelation μ).toReal := by
  have hlocal := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    local_info_le_score H μ X (S i) ⟨i, hi i⟩ (hz i) hX hp hf
  rw [Finset.sum_add_distrib] at hlocal
  have : IsProbabilityMeasure (μ.map (ScalarIC.words X)) :=
    (Measure.isProbabilityMeasure_map_iff (ScalarIC.measurable_words hX).aemeasurable).mpr inferInstance
  have hm := ScalarIC.totalCorrelation_map_words μ hX
  have hscore := h.2.2 hn _ (H.average_map_words μ hX hp) (ne_top_of_le_ne_top hf hm)
  have hprice := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf hm) h.2.1
  have ht := tc_sum_le μ S D hcount hf
  linarith only [hlocal, hscore, hprice, ht]

end LocalChannel
end Networks.GapLocal
