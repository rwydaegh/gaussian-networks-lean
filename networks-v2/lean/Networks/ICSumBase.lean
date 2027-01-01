import Networks.CoreModel

/-! Average power and the independent additional user for scalar interference channels. -/

noncomputable section

namespace Networks.ScalarIC

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory
  InformationTheory Filter
open scoped ENNReal Topology

variable {ι : Type} (H : ScalarIC ι)

/-- The extra transmitter and receiver at `none` form a separate scalar channel. -/
def adjoin (g : ℚ) : ScalarIC (Option ι) where
  gain
    | none, none => g
    | some i, some j => H.gain i j
    | _, _ => 0
  power
    | none => 1
    | some i => H.power i
  power_nonneg
    | none => zero_le_one
    | some i => H.power_nonneg i

variable [Fintype ι]

/-- Every sender has its own mean power budget under the independent uniform law. -/
def averageRegion : Set (ι → ℝ) :=
  {R | (∀ i, 0 ≤ R i) ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ u : ι → User n,
      H.average (messages u) (fun j => (u j).X) ∧ (∀ i, R i - ε ≤ (u i).rate) ∧
        H.jointError u ≤ ε}

def averageSumCapacity : ℝ := sSup ((fun R : ι → ℝ => ∑ i, R i) '' H.averageRegion)

theorem region_subset_averageRegion : H.region ⊆ H.averageRegion := by
  intro R hR
  refine ⟨hR.1, fun ε hε N => ?_⟩
  obtain ⟨n, hn, hN, u, hp, hr, he⟩ := hR.2 ε hε N
  exact ⟨n, hn, hN, u, H.average_of_energy u hp, hr, he⟩

private theorem average_discounted {n : ℕ} (u : ι → User n) (i : ι) {ε r : ℝ} (hε : ε ≤ 1)
    (he : H.jointError u ≤ ε) (hr : r - ε ≤ (u i).rate) (hl : 1 / (n : ℝ) ≤ ε) :
    (r - ε) * (1 - ε) - ε ≤
      (H.info (messages u) (fun j => (u j).X) i).toReal / n := by
  have hl₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl' : Real.log 2 / n ≤ ε :=
    (div_le_div_of_nonneg_right hl₂ (Nat.cast_nonneg _)).trans hl
  refine (sub_le_sub (mul_le_mul hr (sub_le_sub_left he 1)
    (sub_nonneg.mpr hε) (u i).rate_nonneg) hl').trans ?_
  rw [User.rate, div_mul_eq_mul_div, mul_comm (Real.log _), ← sub_div]
  exact div_le_div_of_nonneg_right (H.fano u i) (Nat.cast_nonneg _)

/-- The converse uses the actual probability of joint decoding failure at
each block length. There is no upper bound on the message alphabet sizes. -/
theorem average_rate_le_of_codes {R : ι → ℝ} (hR : R ∈ H.averageRegion)
    (s : Finset ι) (C : ℝ)
    (h : ∀ {n : ℕ}, 0 < n → ∀ u : ι → User n, H.average (messages u) (fun j => (u j).X) →
      ∑ i ∈ s, (H.info (messages u) (fun j => (u j).X) i).toReal ≤ n * C) :
    ∑ i ∈ s, R i ≤ C := by
  let f := fun ε : ℝ => ∑ i ∈ s, ((R i - ε) * (1 - ε) - ε)
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, R i)) := by
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε'
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε from hε)
  obtain ⟨m, hm, hNm, c, hp, hr, he⟩ := hR.2 ε hε (N + 1)
  have hl : 1 / (m : ℝ) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity)
      (show (N : ℝ) + 1 ≤ m by exact_mod_cast hNm)).trans hN.le
  refine (Finset.sum_le_sum (s := s)
    (fun i _ => H.average_discounted c i (le_of_lt hε') he (hr i) hl)).trans ?_
  rw [← Finset.sum_div]
  exact (div_le_iff₀' (by positivity : 0 < (m : ℝ))).mpr (h hm c hp)

theorem sum_rate_le_average {C K : ℝ} (h : H.DependencePrice C K)
    {R : ι → ℝ} (hR : R ∈ H.averageRegion) : ∑ i, R i ≤ C := by
  apply H.average_rate_le_of_codes hR
  intro n hn u hp
  have ht : totalCorrelation (messages u) = 0 := totalCorrelation_pi _
  have hb := h.real hn (messages u) (fun j => (u j).X) (fun _ => measurable_of_finite _)
    hp (by rw [ht]; exact ENNReal.zero_ne_top)
  simpa only [ht, ENNReal.toReal_zero, mul_zero, add_zero] using hb

theorem expected_energy_eq {n : ℕ} (u : ι → User n) (i : ι) :
    (∫ w, ‖(u i).X (w i)‖ ^ 2 ∂messages u) =
      ∫ m, ‖(u i).X m‖ ^ 2 ∂Fano.uniform (u i).M := by
  have h : MeasurePreserving (Function.eval i) (messages u) (Fano.uniform (u i).M) :=
    measurePreserving_eval _ i
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (measurable_of_finite _).aestronglyMeasurable]

end Networks.ScalarIC
