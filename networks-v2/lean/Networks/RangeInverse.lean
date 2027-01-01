import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace Networks.Range

/-- The supremum of the rational heights that pass the strict lower test is the
height at which the continuous increasing rate reaches the target. -/
theorem inverse_of_lower_tests {f : ℝ → ℝ} {A : ℝ}
    (hc : ContinuousOn f (Set.Icc 0 1)) (hm : StrictMonoOn f (Set.Icc 0 1))
    (h0 : f 0 < A) (h1 : A < f 1) :
    f (sSup (insert 0 {x : ℝ | ∃ z : ℚ, 0 ≤ z ∧ z ≤ 1 ∧ f z < A ∧ x = (z : ℝ)})) = A := by
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc zero_le_one hc
    (show A ∈ Set.Icc (f 0) (f 1) from ⟨h0.le, h1.le⟩)
  let S := insert 0 {x : ℝ | ∃ z : ℚ, 0 ≤ z ∧ z ≤ 1 ∧ f z < A ∧ x = (z : ℝ)}
  change f (sSup S) = A
  have hz : (0 : ℝ) ∈ S := Set.mem_insert _ _
  have hupper : ∀ x ∈ S, x ≤ r := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨q, hq0, hq1, hqf, rfl⟩
    · exact hr.1
    · have hq : (q : ℝ) ∈ Set.Icc 0 1 :=
        ⟨Rat.cast_nonneg.mpr hq0, by exact_mod_cast hq1⟩
      rw [← hfr] at hqf
      exact ((hm.lt_iff_lt hq hr).mp hqf).le
  have hbounded : BddAbove S := ⟨r, hupper⟩
  have hs : sSup S = r := by
    apply le_antisymm (csSup_le ⟨0, hz⟩ hupper)
    by_contra! hlt
    obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hlt
    have hq : (q : ℝ) ∈ Set.Icc 0 1 :=
      ⟨(le_csSup hbounded hz).trans hsq.le, hqr.le.trans hr.2⟩
    have hqf : f q < A := hfr ▸ hm hq hr hqr
    have hmem : (q : ℝ) ∈ S := Set.mem_insert_of_mem _
      ⟨q, Rat.cast_nonneg.mp hq.1, by exact_mod_cast hq.2, hqf, rfl⟩
    exact (not_lt_of_ge (le_csSup hbounded hmem)) hsq
  rw [hs, hfr]

end Networks.Range
