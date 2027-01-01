import Networks.GapAugCutMiddle
import Networks.CutCovarianceRows

/-! Before the P relays, only the individual noisy R-to-P links cross. -/

noncomputable section

namespace Networks.GapAugCut

open Gap Matrix FullRelayChannel MeasureTheory
open scoped Classical ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p : ℕ}

private def leftSide : AugNode m p ι → Bool
  | .first _ | .main (.R _) => true
  | _ => false

private def entrance : Finset (AugNode m p ι) := Finset.univ.filter (fun i => leftSide i = true)

omit [DecidableEq ι] in
private theorem mem_entrance (v : AugNode m p ι) : v ∈ entrance ↔ leftSide v = true := by
  rw [entrance,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]

private def inputR (i : ι) : CutIndex.Input (entrance (m := m) (p := p) (ι := ι)) :=
  some ⟨.main (.R i), by simp [mem_entrance,leftSide]⟩

private def outputP (i : ι) : CutIndex.Output (entrance (m := m) (p := p) (ι := ι)) :=
  some ⟨.main (.P i), by simp [mem_entrance,leftSide]⟩

omit [DecidableEq ι] in
private theorem outputP_injective : Function.Injective (outputP (m := m) (p := p) (ι := ι)) := by
  intro i j h
  simpa [outputP] using h

variable (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)

local notation "H" => full C h focus m p
local notation "S" => entrance (m := m) (p := p) (ι := ι)

private theorem crossing_p (i : ι) (j : CutIndex.Input S) :
    (H).realCrossing S (outputP i) j = if j = inputR i then (h i : ℝ) else 0 := by
  rcases j with _ | ⟨j,hj⟩
  · simp [outputP,inputR,full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augSource]
  cases j with
  | first j => simp [outputP,inputR,full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augGain]
  | main j =>
    cases j <;> try solve | simp [mem_entrance,leftSide] at hj
    simp [outputP,inputR,full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augGain,gain]
    split_ifs <;> simp
  | last j | pad j => simp [mem_entrance,leftSide] at hj

private theorem crossing_other (i : CutIndex.Output S) (hi : ∀ t : ι, i ≠ outputP t)
    (j : CutIndex.Input S) : (H).realCrossing S i j = 0 := by
  rcases i with _ | ⟨i,hiS⟩
  · rcases j with _ | ⟨j,hj⟩
    · simp [full,CutIndex.realCrossing,CutIndex.crossing]
    cases j with
    | first j => simp [full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augSink]
    | main j =>
      cases j <;> try solve | simp [mem_entrance,leftSide] at hj
      simp [full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augSink]
    | last j | pad j => simp [mem_entrance,leftSide] at hj
  have hz : ∀ t : ι, i ≠ .main (.P t) := by
    intro t ht
    apply hi t
    exact congrArg some (Subtype.ext ht)
  rcases j with _ | ⟨j,hj⟩
  · cases i <;> try solve | simp [mem_entrance,leftSide] at hiS
    case main v =>
      cases v <;> try solve | simp [mem_entrance,leftSide] at hiS
      all_goals simp [full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augSource]
    all_goals simp [full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augSource]
  cases j with
  | first j =>
    cases i <;> try solve | simp [mem_entrance,leftSide] at hiS
    case main v =>
      cases v <;> try solve | simp [mem_entrance,leftSide] at hiS
      all_goals simp [full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augGain]
    all_goals simp [full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augGain]
  | main j =>
    cases j <;> try solve | simp [mem_entrance,leftSide] at hj
    cases i <;> try solve | simp [mem_entrance,leftSide] at hiS
    case main v =>
      cases v <;> try solve | exact (hz _ rfl).elim | simp [mem_entrance,leftSide] at hiS
      all_goals simp [full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augGain,gain]
    all_goals simp [full,augChannel,CutIndex.realCrossing,CutIndex.crossing,augGain]
  | last j | pad j => simp [mem_entrance,leftSide] at hj

private theorem entrance_rows :
    (∑ i, Real.log (1 + (∑ j, |(H).cutMatrix S i j|) ^ 2)) / 2 = total h := by
  let e := Fintype.equivFin (CutIndex.Output S)
  let f := Fintype.equivFin (CutIndex.Input S)
  let B := (H).realCrossing S
  let q (i : CutIndex.Output S) := Real.log (1 + (∑ j, |B i j|) ^ 2)
  let rows : Finset (CutIndex.Output S) :=
    Finset.univ.map ⟨outputP,outputP_injective⟩
  have he (i : CutIndex.Output S) : (∑ j, |(H).cutMatrix S (e i) j|) = ∑ j, |B i j| := by
    rw [← Equiv.sum_comp f]
    simp [cutMatrix,e,f,B]
  have hall : (∑ i, Real.log (1 + (∑ j, |(H).cutMatrix S i j|) ^ 2)) = ∑ i, q i := by
    rw [← Equiv.sum_comp e]
    simp only [he,q]
  have hout (i : CutIndex.Output S) (hi : i ∉ rows) : q i = 0 := by
    have hx (v : ι) : i ≠ outputP v := by
      intro hv
      exact hi (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,hv.symm⟩)
    simp [q,B,crossing_other C h focus i hx]
  have hrow (i : ι) : q (outputP i) = Real.log (1 + (h i : ℝ)^2) := by
    unfold q B
    simp only [crossing_p C h focus, abs_ite, abs_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sq_abs]
  rw [hall, ← Finset.sum_subset (Finset.subset_univ rows) (fun i _ hi => hout i hi)]
  simp only [rows,Finset.sum_map,Function.Embedding.coeFn_mk,hrow,total,gateRate,Finset.sum_div]

/-- The gate sum upper-bounds the ordinary cut-set value. -/
theorem cutSet_le_total : (H).cutSet ≤ ENNReal.ofReal (total h) := by
  apply iSup_le
  intro μ
  refine (iInf_le _ S).trans ?_
  have hfin := ((H).cutInformation_entropy μ.property S).1
  apply (ENNReal.le_ofReal_iff_toReal_le hfin (total_nonneg h)).mpr
  rw [← entrance_rows C h focus (m := m) (p := p)]
  exact (H).cutInformation_le_sum_rows μ.property S

end Networks.GapAugCut

#print axioms Networks.GapAugCut.cutSet_le_total
