import Networks.ExactReceiver
import Networks.ExactSilentLower

/-!
# Exact one-message capacity with a fixed number of relays

For each calibrated neighborhood the response is fixed before the choice
of any core channel or branch gain. Both the positive branch and its omission
use the same carrier type. In the latter case the two branch vertices are
isolated. The operational result below has only the hypotheses on the core
and the numerical parameters.
-/

noncomputable section
namespace Networks.Exact

variable {k : ℕ} {T C₀ K : ℝ}

/-- The two branch vertices are isolated by setting their gain to zero.
Their empty label has a unique word. -/
theorem receiver_proofs_zero (A : Calibration k T C₀ K) (H : ScalarIC (Fin k))
    (r : Fin k → ℝ) (hUnit : ∀ i, H.power i = 1)
    (hrT : ∀ i, 0 < r i ∧ r i < 3*T/4)
    (hC : |(∑ i, r i) - C₀| < A.radius) : ReceiverProofs A H r 0 := by
  obtain ⟨δ, hδ, hLower⟩ := exists_lower_zero A H r hrT hC
  exact ⟨δ, hδ, fun G hG hm hdig =>
    ⟨hLower G hG hm hdig, fun _ hn c hp => Phys.observation_facts H G 0 hUnit c hn hp⟩⟩

/-- Direct use of the transfer at a previously chosen calibration.
This version lets a caller reuse the same response across core channels. -/
theorem calibrated_capacity (A : Calibration k T C₀ K) (hs : T < 1 / (40 * (k : ℝ)))
    (H : ScalarIC (Fin k)) (r : Fin k → ℝ) (g : ℚ) (hg : 0 ≤ g)
    (hUnit : ∀ i, H.power i = 1) (hr : r ∈ H.region)
    (hrT : ∀ i, 0 < r i ∧ r i < 3*T/4)
    (hC : |(∑ i, r i) - C₀| < A.radius) (hprice : H.DependencePrice (∑ i, r i) K) :
    ∃ G : Gains k (Fin k), G.PositiveDyadic ∧ Matched A G ∧
      (channel H G g).capacity = A.U (∑ i, r i) + D g ∧
      (channel H G g).averageCapacity = A.U (∑ i, r i) + D g ∧
      (channel H G g).maximalCapacity = A.U (∑ i, r i) + D g ∧
      (IsComputableReal (channel H G g).capacity ↔ IsComputableReal H.sumCapacity) := by
  have hrec : ReceiverProofs A H r g := by
    rcases hg.eq_or_lt with he | hpos
    · subst g
      exact receiver_proofs_zero A H r hUnit hrT hC
    · exact receiver_proofs A H r g hpos hUnit hrT hC
  obtain ⟨G, hd, hm, hlower, hcon⟩ := physical_of_receivers A H r g hs hrec
  obtain ⟨hcap, havg⟩ := capacity_eq A H G g r hm hUnit hr hrT hC hprice hlower hcon
  refine ⟨G, hd, hm, hcap, havg, (channel H G g).maximalCapacity_eq_capacity.trans hcap, ?_⟩
  rw [hcap, H.sumCapacity_eq_of_price hr hprice]
  have hD := D_computable (IsComputableReal.ratCast g)
  constructor
  · intro h
    apply (A.U_computable_iff hC).mp
    simpa only [add_sub_cancel_right] using h.sub hD
  · exact fun h => ((A.U_computable_iff hC).mpr h).add hD

/-- One-message relay transfer. For nonnegative rational branch gains,
including all positive dyadics, the value is U(C) plus the branch rate.
The special case g = 0 gives the value U(C) alone. For any two instances
with the same core support and branch presence, channel_support identifies
the nonzero positions of all three physical gain maps. -/
theorem exact_capacity (hk : 0 < k) (hT : 0 < T) (hs : T < 1 / (40 * (k : ℝ)))
    (hc : 0 ≤ C₀) (hcs : C₀ ≤ 3 * (k : ℝ) * T / 4) (hK : 0 ≤ K) :
    ∃ A : Calibration k T C₀ K, 0 < A.radius ∧
      (∀ C : ℝ, |C - C₀| < A.radius →
        AnalyticAt ℝ A.U C ∧ 0 < deriv A.U C ∧ 0 < A.U C ∧ A.U C < 6 * (k : ℝ)^2 * T ∧
        (IsComputableReal (A.U C) ↔ IsComputableReal C)) ∧
      ∀ (H : ScalarIC (Fin k)) (r : Fin k → ℝ) (g : ℚ), 0 ≤ g →
        (∀ i, H.power i = 1) → r ∈ H.region → (∀ i, 0 < r i ∧ r i < 3*T/4) →
        |(∑ i, r i) - C₀| < A.radius → H.DependencePrice (∑ i, r i) K →
        ∃ G : Gains k (Fin k), G.PositiveDyadic ∧ Matched A G ∧
          (channel H G g).capacity = A.U (∑ i, r i) + D g ∧
          (channel H G g).averageCapacity = A.U (∑ i, r i) + D g ∧
          (channel H G g).maximalCapacity = A.U (∑ i, r i) + D g ∧
          (IsComputableReal (channel H G g).capacity ↔ IsComputableReal H.sumCapacity) := by
  obtain ⟨A⟩ := exists_calibration hk hT hs hc hcs hK
  exact ⟨A, A.radius_pos, fun C h => ⟨A.analyticAt_U h, A.deriv_U_pos h,
    (A.U_size h).1, (A.U_size h).2, A.U_computable_iff h⟩, calibrated_capacity A hs⟩

theorem capacity_without_branch (A : Calibration k T C₀ K) (hs : T < 1 / (40 * (k : ℝ)))
    (H : ScalarIC (Fin k)) (r : Fin k → ℝ) (hUnit : ∀ i, H.power i = 1)
    (hr : r ∈ H.region) (hrT : ∀ i, 0 < r i ∧ r i < 3*T/4)
    (hC : |(∑ i, r i) - C₀| < A.radius) (hprice : H.DependencePrice (∑ i, r i) K) :
    ∃ G : Gains k (Fin k), G.PositiveDyadic ∧ Matched A G ∧
      (channel H G 0).capacity = A.U (∑ i, r i) ∧
      (channel H G 0).averageCapacity = A.U (∑ i, r i) ∧
      (channel H G 0).maximalCapacity = A.U (∑ i, r i) := by
  obtain ⟨G, hd, hm, hp, ha, hx, _⟩ :=
    calibrated_capacity A hs H r 0 le_rfl hUnit hr hrT hC hprice
  have hzero : D ((0 : ℚ) : ℝ) = 0 := by norm_num [D]
  rw [hzero, add_zero] at hp ha hx
  exact ⟨G, hd, hm, hp, ha, hx⟩

end Networks.Exact

#print axioms Networks.Exact.exact_capacity
#print axioms Networks.Exact.capacity_without_branch
