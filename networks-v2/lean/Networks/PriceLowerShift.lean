import Letters.Channel

/-!
A uniform bound on the change in decoder error under a fixed shift.
Only the positive part of the density difference is needed, and this
is dominated by the unshifted probability density.
-/
noncomputable section

namespace Networks.Price

open Letters.Channel Letters.GaussianList MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {B : ℕ}

private theorem norm_pdf_integrable : Integrable (pdf 1 : Space B → ℝ) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (integral_pdf one_pos))

private def excess (w z : Space B) : ℝ :=
  max (pdf 1 z - pdf 1 (w + z)) 0

private theorem excess_continuous (w : Space B) : Continuous (excess w) :=
  ((continuous_pdf 1).sub ((continuous_pdf 1).comp (continuous_const.add continuous_id))).max
    continuous_const

private theorem excess_le (w z : Space B) : ‖excess w z‖ ≤ pdf 1 z := by
  rw [excess, Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (pdf_pos one_pos _).le) (pdf_pos one_pos _).le

private theorem excess_tendsto :
    Tendsto (fun w : Space B => ∫ z, excess w z) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun w : Space B => ∫ z, excess w z) (𝓝 0)
      (𝓝 (∫ z, excess (0 : Space B) z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (pdf 1)
      (Eventually.of_forall fun w => (excess_continuous w).aestronglyMeasurable)
      (Eventually.of_forall fun w => ae_of_all _ (excess_le w))
      norm_pdf_integrable (ae_of_all _ fun z => ?_)
    have hc : Continuous (fun w => excess w z) :=
      (continuous_const.sub ((continuous_pdf 1).comp (continuous_id.add continuous_const))).max
        continuous_const
    exact hc.tendsto _
  simpa [excess] using ht

private theorem gaussian_real {S : Set (Space B)} (hs : MeasurableSet S) :
    (stdGaussian (Space B)).real S = ∫ z, S.indicator (pdf 1) z := by
  rw [← integral_indicator_one hs, ← gaussian_one, Letters.GaussianList.integral_gaussian one_pos]
  exact integral_congr_ae (ae_of_all _ fun z => by
    by_cases hz : z ∈ S <;> simp [hz])

private theorem shift_error {S : Set (Space B)} (hs : MeasurableSet S) (w : Space B) :
    (stdGaussian (Space B)).real {z | w + z ∈ S} ≤
      (stdGaussian (Space B)).real S + ∫ z, excess w z := by
  let T := {z | w + z ∈ S}
  have ht : MeasurableSet T := hs.preimage (measurable_const.add measurable_id)
  have hi : Integrable (fun z => pdf 1 (w + z)) := by
    by_contra h
    have hu := integral_undef h
    rw [integral_add_left_eq_self (Letters.GaussianList.pdf 1) w, integral_pdf one_pos] at hu
    exact one_ne_zero hu
  have hi' : Integrable (fun z => S.indicator (pdf 1) (w + z)) := by
    exact (hi.indicator ht).congr (ae_of_all _ fun z => by
      by_cases hz : w + z ∈ S <;> simp [T, hz])
  have he : Integrable (excess w) :=
    norm_pdf_integrable.mono' (excess_continuous w).aestronglyMeasurable (ae_of_all _ (excess_le w))
  rw [gaussian_real ht, gaussian_real hs, ← integral_add_left_eq_self (S.indicator (pdf 1)) w,
    ← integral_add hi' he]
  refine integral_mono (norm_pdf_integrable.indicator ht) (hi'.add he) fun z => ?_
  by_cases hz : w + z ∈ S
  · simp only [T, Set.indicator, Set.mem_ofPred_eq, hz, ↓reduceIte]
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  · simp only [T, Set.indicator, Set.mem_ofPred_eq, hz, ↓reduceIte, zero_add]
    exact le_max_right _ _

/-- At fixed block length, an arbitrarily small additive allowance and
a quadratic cost control all measurable decoding events at once. -/
theorem gaussian_shift {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ S : Set (Space B), MeasurableSet S → ∀ w : Space B,
      (stdGaussian (Space B)).real {z | w + z ∈ S} ≤
        (stdGaussian (Space B)).real S + ε + M * ‖w‖ ^ 2 := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp
    ((excess_tendsto (B := B)).eventually (gt_mem_nhds hε))
  refine ⟨(δ ^ 2)⁻¹, by positivity, ?_⟩
  intro S hs w
  by_cases hw : ‖w‖ < δ
  · exact (shift_error hs w).trans ((add_le_add_right
      (hclose (show dist w 0 < δ by rwa [dist_zero_right])).le _).trans
      (le_add_of_nonneg_right (by positivity)))
  · have hbound : 1 ≤ (δ ^ 2)⁻¹ * ‖w‖ ^ 2 := by
      rw [le_inv_mul_iff₀ (by positivity), mul_one]
      exact pow_le_pow_left₀ hδ.le (le_of_not_gt hw) _
    have hprob : (stdGaussian (Space B)).real {z | w + z ∈ S} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact hprob.trans (hbound.trans (le_add_of_nonneg_left (add_nonneg measureReal_nonneg hε.le)))

end Networks.Price
