import Networks.ICSumBase

/-! A finite independent-input converse controls the supremum of all operational
rates, including the case of no direct links. -/

noncomputable section

namespace Networks.ScalarIC

open Letters Letters.Channel Letters.Operational MeasureTheory

variable {ι : Type} [Fintype ι] (H : ScalarIC ι)

/-- Each receiver's interference-free information bound, before Fano. -/
def DirectBound : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ u : ι → User n,
    H.average (messages u) (fun j => (u j).X) → ∀ i : ι,
    (H.info (messages u) (fun j => (u j).X) i).toReal ≤
      n * (Real.log (1 + (H.gain i i : ℝ)^2 * (H.power i : ℝ)) / 2)

variable {H}

theorem DirectBound.rate_le (hb : H.DirectBound) {R : ι → ℝ} (hR : R ∈ H.averageRegion)
    (i : ι) : R i ≤ Real.log (1 + (H.gain i i : ℝ)^2 * (H.power i : ℝ)) / 2 := by
  classical
  simpa only [Finset.sum_singleton] using H.average_rate_le_of_codes hR {i}
    (Real.log (1 + (H.gain i i : ℝ)^2 * (H.power i : ℝ)) / 2)
    (fun hn u hp => by simpa only [Finset.sum_singleton] using hb hn u hp i)

theorem DirectBound.bdd (hb : H.DirectBound) :
    BddAbove ((fun R : ι → ℝ => ∑ i, R i) '' H.averageRegion) := by
  refine ⟨∑ i, Real.log (1 + (H.gain i i : ℝ)^2 * (H.power i : ℝ)) / 2,?_⟩
  rintro _ ⟨R,hR,rfl⟩
  exact Finset.sum_le_sum (fun i _ => hb.rate_le hR i)

theorem DirectBound.peak_bdd (hb : H.DirectBound) :
    BddAbove ((fun R : ι → ℝ => ∑ i, R i) '' H.region) :=
  hb.bdd.mono (Set.image_mono H.region_subset_averageRegion)

theorem DirectBound.nonneg (hb : H.DirectBound) : 0 ≤ H.sumCapacity := by
  simpa [sumCapacity] using (le_csSup hb.peak_bdd (Set.mem_image_of_mem _ H.zero_mem))

theorem DirectBound.peak_le_average (hb : H.DirectBound) : H.sumCapacity ≤ H.averageSumCapacity :=
  csSup_le_csSup hb.bdd (Set.Nonempty.image _ ⟨_,H.zero_mem⟩)
    (Set.image_mono H.region_subset_averageRegion)

theorem DirectBound.zero (hb : H.DirectBound) (hz : ∀ i, H.gain i i = 0) :
    H.sumCapacity = 0 ∧ H.averageSumCapacity = 0 := by
  have ha : H.averageSumCapacity ≤ 0 := by
    refine csSup_le (Set.Nonempty.image _ ⟨_,H.region_subset_averageRegion H.zero_mem⟩) ?_
    rintro _ ⟨R,hR,rfl⟩
    exact Finset.sum_nonpos (fun i _ => by simpa [hz i] using hb.rate_le hR i)
  exact ⟨le_antisymm (hb.peak_le_average.trans ha) hb.nonneg,
    le_antisymm ha (hb.nonneg.trans hb.peak_le_average)⟩

end Networks.ScalarIC
