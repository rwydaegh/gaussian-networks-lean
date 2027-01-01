import Networks.ICSumBase

/-! Equivalence with the manuscript's sequential definition. Each sender
has its own message, but every sender uses the same sequence of block lengths.
The extended nonnegative reals allow a lower limit without a boundedness
assumption on the code rates. -/

noncomputable section

namespace Networks.ScalarIC

open Letters Letters.Channel Letters.Operational Filter
open scoped ENNReal Topology

variable {ι : Type} [Fintype ι] (H : ScalarIC ι)

/-- The predicate `P` selects the admissible finite codes. -/
def sequential (P : ∀ n : ℕ, (ι → User n) → Prop) (R : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ R i) ∧ ∃ (n : ℕ → ℕ) (u : ∀ j, ι → User (n j)),
    (∀ j, 0 < n j) ∧ Tendsto n atTop atTop ∧ (∀ j, P (n j) (u j)) ∧
    Tendsto (fun j => H.jointError (u j)) atTop (𝓝 0) ∧
    ∀ i, ENNReal.ofReal (R i) ≤ liminf (fun j => ENNReal.ofReal (u j i).rate) atTop

theorem sequential_iff (P : ∀ n : ℕ, (ι → User n) → Prop) (R : ι → ℝ) :
    H.sequential P R ↔ (∀ i, 0 ≤ R i) ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ u : ι → User n, P n u ∧
        (∀ i, R i - ε ≤ (u i).rate) ∧ H.jointError u ≤ ε := by
  constructor
  · rintro ⟨hr,n,u,hn,ht,hp,he,hlim⟩
    refine ⟨hr,fun ε hε N => ?_⟩
    have h : ∀ᶠ j in atTop, ∀ i, R i - ε ≤ (u j i).rate := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : 0 < R i
      · have hb : ENNReal.ofReal (R i - ε) < ENNReal.ofReal (R i) :=
          (ENNReal.ofReal_lt_ofReal_iff hi).mpr (sub_lt_self _ hε)
        filter_upwards [eventually_lt_of_lt_liminf (hb.trans_le (hlim i))] with j hj
        exact (ENNReal.ofReal_le_ofReal_iff (u j i).rate_nonneg).mp hj.le
      · exact Eventually.of_forall fun j =>
          (sub_nonpos.mpr ((le_of_not_gt hi).trans hε.le)).trans (u j i).rate_nonneg
    obtain ⟨j,hN,hj,he'⟩ := ((ht.eventually (eventually_ge_atTop N)).and
      (h.and (he.eventually (gt_mem_nhds hε)))).exists
    exact ⟨n j,hn j,hN,u j,hp j,hj,le_of_lt he'⟩
  · rintro ⟨hr,h⟩
    choose n hn hN u hp hr' he using
      fun j : ℕ => h (1 / (j + 1 : ℝ)) (by positivity) j
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine ⟨hr,n,u,hn,tendsto_atTop_mono hN tendsto_id,hp,
      squeeze_zero (fun j => ENNReal.toReal_nonneg) he ht,fun i => ?_⟩
    have ht' : Tendsto (fun j : ℕ => R i - 1 / (j + 1 : ℝ)) atTop (𝓝 (R i)) := by
      simpa only [sub_zero] using ht.const_sub (R i)
    refine (ENNReal.tendsto_ofReal ht').liminf_eq.symm.le.trans ?_
    exact liminf_le_liminf (Eventually.of_forall fun j => ENNReal.ofReal_le_ofReal (hr' j i))

theorem mem_region_iff_sequential (R : ι → ℝ) :
    R ∈ H.region ↔ H.sequential (fun _ u => ∀ i, (u i).energy (H.power i : ℝ)) R :=
  (H.sequential_iff _ _).symm

theorem mem_averageRegion_iff_sequential (R : ι → ℝ) :
    R ∈ H.averageRegion ↔ H.sequential
      (fun _ u => H.average (messages u) (fun j => (u j).X)) R :=
  (H.sequential_iff _ _).symm

end Networks.ScalarIC

#print axioms Networks.ScalarIC.mem_region_iff_sequential
#print axioms Networks.ScalarIC.mem_averageRegion_iff_sequential
