import Networks.GapAugCutDet
import Networks.GapAugCutShape
import Networks.GapConverse

/-! Each middle cut carries all gate rates under the same Gaussian law. -/

noncomputable section

namespace Networks.GapAugCut

open Gap Matrix Letters.Channel
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p : ℕ}

/-- The gate rates must fit within the first-user treating-interference-as-noise
rates and the second-user rates given all first inputs. False denotes first. -/
def CoreMargins (C : ScalarIC ι) (h : ι → ℚ) (kind : ι → Bool) : Prop :=
  ∀ i, gateRate (h i : ℝ) ≤ Real.log (1 + (C.gain i i : ℝ)^2 /
    (1 + ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ (kind i = false ∨ kind j = true)),
      (C.gain i j : ℝ)^2)) / 2

/-- The sum of the gate rates in nats. -/
def total (h : ι → ℚ) : ℝ := ∑ i, gateRate (h i : ℝ)

theorem total_nonneg (h : ι → ℚ) : 0 ≤ total h :=
  Finset.sum_nonneg fun i _ => by
    unfold gateRate
    exact div_nonneg (Real.log_nonneg (by linarith [sq_nonneg (h i : ℝ)])) (by norm_num)

omit [DecidableEq ι] in
theorem total_le_card (h : ι → ℚ) (hh : ∀ i, |(h i : ℝ)| ≤ 1) :
    total h ≤ (Fintype.card ι : ℝ) * (Real.log 2 / 2) := by
  unfold total
  have hc : (Fintype.card ι : ℝ) * (Real.log 2 / 2) = ∑ _ : ι, Real.log 2 / 2 := by
    simp
  rw [hc]
  apply Finset.sum_le_sum
  intro i hi
  unfold gateRate
  have ha := sq_le_sq.mpr (le_trans (hh i) (by norm_num : (1 : ℝ) ≤ |1|))
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (by norm_num)

/-- At a middle cut the selected gate columns are decoded in two stages.
The determinant is expanded by adding the late columns before the early ones. -/
theorem middle_le (C : ScalarIC ι) (h : ι → ℚ) (focus : ι) (kind : ι → Bool)
    (hmarg : CoreMargins C h kind) (S : Finset (AugNode m p ι))
    (hR : ∀ i, AugNode.main (.R i) ∈ S) (hD : ∀ i, AugNode.main (.D i) ∉ S) :
    total h ≤ columnRate (residual C h focus S) Finset.univ := by
  choose q hq hav hr using fun i => exists_pick focus i (hR i) (hD i)
  let a : ι ↪ Physical m p ι := ⟨fun i => some (pickSender i (q i)), sender_injective focus q hq⟩
  let receive (i : ι) : CutIndex.Output S := some ⟨pickReceiver i (q i), hr i⟩
  let v : ι → CutIndex.Output S → ℝ := residual C h focus S ∘ a
  let rate : ι → ℝ := fun i => gateRate (h i : ℝ)
  let late : Finset ι := Finset.univ.filter fun i => q i ≠ .core ∨ kind i = true
  let early : Finset ι := Finset.univ.filter fun i => q i = .core ∧ kind i = false
  have hdis : Disjoint late early := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [late, early, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    simp [hj.1, hj.2] at hi
  have union : late ∪ early = Finset.univ := by
    ext i
    by_cases hqi : q i = .core <;> cases hki : kind i <;> simp [late, early, hqi, hki]
  have eval (i j : ι) : v j (receive i) =
      if q i = .core then (if q j = .core then (C.gain i j : ℝ) else 0)
      else if i = j then (h i : ℝ) else 0 := by
    change residual C h focus S (some (pickSender j (q j))) (some ⟨pickReceiver i (q i), hr i⟩) = _
    rw [residual, ite_eq_left (hav j)]
    exact chosen_gain C h focus i j q hq
  have stage (base next : Finset ι) (hd : Disjoint base next)
      (hstage : ∀ i ∈ next, ∀ j ∈ base ∪ next.erase i,
        q i = .core → q j = .core → kind i = false ∨ kind j = true) :
      ∀ i ∈ next, rate i ≤ 0 ∨ ∃ w : CutIndex.Output S → ℝ, w ≠ 0 ∧
        rate i ≤ Real.log (1 + (w ⬝ᵥ v i)^2 /
          (w ⬝ᵥ w + ∑ j ∈ base ∪ next.erase i, (w ⬝ᵥ v j)^2)) / 2 := by
    intro i hi
    refine Or.inr ⟨Pi.single (receive i) 1, unit_ne_zero _, ?_⟩
    simp only [dot_unit, Pi.single_eq_same]
    -- Both stages exclude the column currently being decoded.
    have hprev : i ∉ base := fun hb => Finset.disjoint_left.mp hd hb hi
    have hnot (j) (hj : j ∈ base ∪ next.erase i) : i ≠ j := by
      intro he
      subst j
      simp [hprev] at hj
    by_cases hqi : q i = .core
    · have hI : ∑ j ∈ base ∪ next.erase i, (v j (receive i))^2 ≤
          ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ (kind i = false ∨ kind j = true)),
            (C.gain i j : ℝ)^2 := by
        let use := (base ∪ next.erase i).filter fun j => q j = .core
        have he : ∑ j ∈ base ∪ next.erase i, (v j (receive i))^2 =
            ∑ j ∈ use, (C.gain i j : ℝ)^2 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hqj : q j = .core <;> simp [eval, hqi, hqj]
        rw [he]
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => sq_nonneg _)
        intro j hj
        obtain ⟨hj, hqj⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnot j hj).symm, hstage i hi j hj hqi hqj⟩
      rw [eval, ite_eq_left hqi, ite_eq_left hqi]
      refine (hmarg i).trans (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (by norm_num))
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (add_le_add le_rfl hI))
    · have hz : ∑ j ∈ base ∪ next.erase i, (v j (receive i))^2 = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [eval, hqi, hnot j hj]
      rw [hz]
      simp [eval, hqi, rate, gateRate]
  have hlate : ∑ i ∈ late, rate i ≤ columnRate v late := by
    have hl := sum_le_columnRate v ∅ late (by simp) rate (stage ∅ late (by simp) (by
      intro i hi j hj _ hj'
      have hjlate : j ∈ late := Finset.mem_of_mem_erase (by simpa using hj)
      exact Or.inr ((Finset.mem_filter.mp hjlate).2.resolve_left (not_not_intro hj'))))
    simpa using hl
  have hearly : columnRate v late + ∑ i ∈ early, rate i ≤ columnRate v (late ∪ early) := by
    apply sum_le_columnRate v late early hdis rate
    apply stage late early hdis
    intro i hi j hj hqi hqj
    exact Or.inl (Finset.mem_filter.mp hi).2.2
  calc
    total h = (∑ i ∈ late, rate i) + ∑ i ∈ early, rate i := by
      rw [← Finset.sum_union hdis, union]
      rfl
    _ ≤ columnRate v (late ∪ early) := (add_le_add hlate le_rfl).trans hearly
    _ ≤ columnRate (residual C h focus S) Finset.univ := by
      rw [union, show v = residual C h focus S ∘ a from rfl, columnRate_map]
      exact columnRate_mono _ (Finset.subset_univ _)

end Networks.GapAugCut
