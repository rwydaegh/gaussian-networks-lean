import Networks.ICSumSelect
import Networks.ICSumAppend
import Networks.RangeBits

/-! A fixed number of scalar users realizes every nonnegative left-c.e.
target once the priced core and its effective nominal data are supplied. -/

noncomputable section

namespace Networks.ICSum

variable {k : ℕ} {H₀ : ScalarIC (Fin k)}

/-- The extra transmitter has one direct edge. For positive targets every
nonzero gain is a positive dyadic and the mask is fixed before the choice
of unit and target. At zero only the direct edges are removed. -/
theorem realization_dyadic (hf : Range.DualFamily H₀) (u : ℝ)
    (hu : u = 1 ∨ u = Real.log 2) (A : ℝ) (ha : 0 ≤ A) (hl : LeftCE A) :
    ∃ H : ScalarIC (Option (Fin k)), (∀ i, H.power i = 1) ∧
      (∀ i j, H.gain i j ≠ 0 ↔ (H₀.adjoin 1).gain i j ≠ 0 ∧ (0 < A ∨ i ≠ j)) ∧
      (∀ i j, H.gain i j ≠ 0 → Exact.PosDyadic (H.gain i j)) ∧
      H.sumCapacity / u = A ∧ H.averageSumCapacity / u = A := by
  rcases ha.eq_or_lt with hzero | hpos
  · subst A
    let H : ScalarIC (Option (Fin k)) := ScalarIC.unit fun i j =>
      if (H₀.adjoin 1).gain i j ≠ 0 ∧ i ≠ j then 1 else 0
    have hz : ∀ i, H.gain i i = 0 := by simp [H, ScalarIC.unit]
    obtain ⟨hp,he⟩ := ScalarIC.DirectBound.zero H.directBound hz
    refine ⟨H, fun _ => rfl, ?_, ?_, by rw [hp, zero_div], by rw [he, zero_div]⟩
    · intro i j
      simp [H, ScalarIC.unit]
    · intro i j
      dsimp [H, ScalarIC.unit]
      split
      · exact fun _ => ⟨zero_lt_one, 1, 0, by norm_num⟩
      · exact fun h => (h rfl).elim
  have hunit : 0 < u := by
    rcases hu with rfl | rfl
    · exact zero_lt_one
    · exact Real.log_pos (by norm_num)
  have heff : LeftCE (A * u) := by
    rcases hu with rfl | rfl
    · rwa [mul_one]
    · exact Range.leftCE_mul_nonneg hl (Range.leftCE_of_computable IsComputableReal.log_two)
        ha hunit.le
  obtain ⟨T,K,C,g,hg,⟨H,r,hmask,hd,hp,hr,_,hC,hprice⟩,htarget⟩ :=
    hf.select_ic (mul_pos hpos hunit) heff
  obtain ⟨hpeak,havg⟩ := H.adjoin_sum g hg.1 hr hprice
  have heq : (∑ i, r i) + Real.log (1 + (g:ℝ)^2) / 2 = A * u := by
    rw [hC]
    exact htarget
  refine ⟨H.adjoin g, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · rfl
    · exact hp i
  · rintro (_ | i) (_ | j) <;> simp [ScalarIC.adjoin, hpos, hg.1.ne', hmask]
  · rintro (_ | i) (_ | j)
    · exact fun _ => hg
    · exact fun h => (h rfl).elim
    · exact fun h => (h rfl).elim
    · exact hd i j
  · exact (div_eq_iff hunit.ne').mpr (hpeak.trans heq)
  · exact (div_eq_iff hunit.ne').mpr (havg.trans heq)

/-- The two operational power conventions attain the same prescribed rate
in nats or bits. The number of users is always k + 1. -/
theorem realization (hf : Range.DualFamily H₀) (u : ℝ)
    (hu : u = 1 ∨ u = Real.log 2) (A : ℝ) (ha : 0 ≤ A) (hl : LeftCE A) :
    ∃ H : ScalarIC (Option (Fin k)), (∀ i, H.power i = 1) ∧
      H.sumCapacity / u = A ∧ H.averageSumCapacity / u = A := by
  obtain ⟨H, hp, _, _, hpeak, havg⟩ := realization_dyadic hf u hu A ha hl
  exact ⟨H, hp, hpeak, havg⟩

end Networks.ICSum

#print axioms Networks.ICSum.realization_dyadic
#print axioms Networks.ICSum.realization
