import Networks.GapAugCutMiddle

/-! Cuts through either terminal bank, and the zero-bank direct cases. -/

noncomputable section

namespace Networks.GapAugCut

open Gap Matrix Letters.Channel
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p : ℕ}

private theorem bank_partition (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (S : Finset (AugNode m p ι)) (mk : Fin m ↪ AugNode m p ι)
    (extra : Physical m p ι) (row : CutIndex.Output S)
    (hextra : ∀ a, extra ≠ some (mk a))
    (hbase : ∀ a, mk a ∈ S → residual C h focus S (some (mk a)) row = 1)
    (hrows : ∀ a (ha : mk a ∉ S), residual C h focus S extra (some ⟨mk a, ha⟩) = 1)
    (hzero : ∀ a (_ha : mk a ∈ S) b (hb : mk b ∉ S),
      residual C h focus S (some (mk a)) (some ⟨mk b, hb⟩) = 0) :
    Real.log (1 + (m : ℝ)) / 2 ≤ columnRate (residual C h focus S) Finset.univ := by
  let left : Finset (Fin m) := Finset.univ.filter fun a => mk a ∈ S
  let right : Finset (Fin m) := Finset.univ.filter fun a => mk a ∉ S
  let send : Fin m ↪ Physical m p ι := ⟨fun a => some (mk a), fun _ _ h => mk.injective (Option.some.inj h)⟩
  let recv : {a // a ∈ right} ↪ CutIndex.Output S :=
    ⟨fun a => some ⟨mk a, (Finset.mem_filter.mp a.property).2⟩, by
      intro a b hab
      apply Subtype.ext
      exact mk.injective (congrArg Subtype.val (Option.some.inj hab))⟩
  let base := left.map send
  let rows := right.attach.map recv
  have hcd : base.card + rows.card = m := by
    change (left.map send).card + (right.attach.map recv).card = m
    rw [Finset.card_map, Finset.card_map, Finset.card_attach]
    simpa [left, right] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun a => mk a ∈ S)
  have he : extra ∉ base := by
    intro hx
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hx
    exact hextra a ha.symm
  have hb (j) (hj : j ∈ base) : residual C h focus S j row = 1 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
    exact hbase a (Finset.mem_filter.mp ha).2
  have hr (i) (hi : i ∈ rows) : residual C h focus S extra i = 1 := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact hrows a (Finset.mem_filter.mp a.property).2
  have hz (j) (hj : j ∈ base) (i) (hi : i ∈ rows) : residual C h focus S j i = 0 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hi
    exact hzero a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp b.property).2
  have hbank := bankRate_le (residual C h focus S) base extra row rows he hb hr hz
  have hprod : 1 + (m : ℝ) ≤ (1 + (base.card : ℝ)) * (1 + (rows.card : ℝ)) := by
    have hc : (base.card : ℝ) + (rows.card : ℝ) = (m : ℝ) := by exact_mod_cast hcd
    nlinarith only [hc, mul_nonneg (Nat.cast_nonneg (α := ℝ) base.card) (Nat.cast_nonneg (α := ℝ) rows.card)]
  have hlog := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  calc
    _ ≤ columnRate _ (insert extra base) := by linarith only [hlog, hbank]
    _ ≤ _ := columnRate_mono _ (Finset.subset_univ _)

omit [DecidableEq ι] in
private theorem bank_total_le (h : ι → ℚ) (hh : ∀ i, |(h i : ℝ)| ≤ 1)
    (hm : 2 ^ Fintype.card ι ≤ m) : total h ≤ Real.log (1 + (m : ℝ)) / 2 := by
  apply (total_le_card h hh).trans
  have hm' : (2 : ℝ) ^ Fintype.card ι ≤ (m : ℝ) := by exact_mod_cast hm
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Fintype.card ι)
    (show (2 : ℝ) ^ Fintype.card ι ≤ 1 + (m : ℝ) from by linarith)
  rw [Real.log_pow] at hl
  linarith

/-- The cut crosses the input end because an R relay remains outside. -/
theorem source_le (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (hh : ∀ i, |(h i : ℝ)| ≤ 1) (hm : m = 0 ∨ 2 ^ Fintype.card ι ≤ m)
    (S : Finset (AugNode m p ι)) (i : ι) (hi : AugNode.main (.R i) ∉ S) :
    total h ≤ columnRate (residual C h focus S) Finset.univ := by
  let row : CutIndex.Output S := some ⟨.main (.R i), hi⟩
  rcases hm with hm | hm
  · have hedge := rowRate_le (residual C h focus S) {none} row
    have hd : residual C h focus S none row = (endpointGain (Fintype.card ι) : ℝ) := by
      simp [row, residual, available, labelGain, physicalGain, augSource, hm]
    rw [Finset.sum_singleton, hd] at hedge
    calc
      _ ≤ (Fintype.card ι : ℝ) * (Real.log 2 / 2) := total_le_card h hh
      _ ≤ _ := (endpoint_rate_margin _).le
      _ ≤ _ := hedge
      _ ≤ _ := columnRate_mono _ (Finset.subset_univ _)
  · apply (bank_total_le h hh hm).trans
    apply bank_partition C h focus S ⟨AugNode.first, fun _ _ H => AugNode.first.inj H⟩ none row
    · simp
    · intro a ha
      change AugNode.first a ∈ S at ha
      change residual C h focus S (some (.first a)) row = 1
      simp [row, residual, available, labelGain, physicalGain, augGain, ha]
    · intro a ha
      change AugNode.first a ∉ S at ha
      change residual C h focus S none (some ⟨.first a, ha⟩) = 1
      simp [residual, available, labelGain, physicalGain, augSource]
    · intro a ha b hb
      simp [residual, available, labelGain, physicalGain, augGain]

/-- The cut crosses the output end because a D relay is inside. -/
theorem sink_le (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (hh : ∀ i, |(h i : ℝ)| ≤ 1) (hm : m = 0 ∨ 2 ^ Fintype.card ι ≤ m)
    (S : Finset (AugNode m p ι)) (i : ι) (hi : AugNode.main (.D i) ∈ S) :
    total h ≤ columnRate (residual C h focus S) Finset.univ := by
  let extra : Physical m p ι := some (.main (.D i))
  rcases hm with hm | hm
  · have hedge := rowRate_le (residual C h focus S) {extra} none
    have hd : residual C h focus S extra none = (endpointGain (Fintype.card ι) : ℝ) := by
      simp [extra, residual, available, labelGain, physicalGain, augSink, hi, hm]
    rw [Finset.sum_singleton, hd] at hedge
    calc
      _ ≤ (Fintype.card ι : ℝ) * (Real.log 2 / 2) := total_le_card h hh
      _ ≤ _ := (endpoint_rate_margin _).le
      _ ≤ _ := hedge
      _ ≤ _ := columnRate_mono _ (Finset.subset_univ _)
  · apply (bank_total_le h hh hm).trans
    apply bank_partition C h focus S ⟨AugNode.last, fun _ _ H => AugNode.last.inj H⟩ extra none
    · simp [extra]
    · intro a ha
      change AugNode.last a ∈ S at ha
      change residual C h focus S (some (.last a)) none = 1
      simp [residual, available, labelGain, physicalGain, augSink, ha]
    · intro a ha
      change AugNode.last a ∉ S at ha
      change residual C h focus S extra (some ⟨.last a, ha⟩) = 1
      simp [extra, residual, available, labelGain, physicalGain, augGain, hi]
    · intro a ha b hb
      simp [residual, available, labelGain, physicalGain, augGain]

/-- The single Gaussian assignment meets the gate sum in all cut shapes. -/
theorem all_cuts_le (C : ScalarIC ι) (h : ι → ℚ) (focus : ι) (kind : ι → Bool)
    (hh : ∀ i, |(h i : ℝ)| ≤ 1) (hmarg : CoreMargins C h kind)
    (hm : m = 0 ∨ 2 ^ Fintype.card ι ≤ m) (S : Finset (AugNode m p ι)) :
    total h ≤ columnRate (residual C h focus S) Finset.univ := by
  by_cases hR : ∀ i, AugNode.main (.R i) ∈ S
  · by_cases hD : ∀ i, AugNode.main (.D i) ∉ S
    · exact middle_le C h focus kind hmarg S hR hD
    · push Not at hD
      obtain ⟨i, hi⟩ := hD
      exact sink_le C h focus hh hm S i hi
  · push Not at hR
    obtain ⟨i, hi⟩ := hR
    exact source_le C h focus hh hm S i hi

end Networks.GapAugCut
