import Networks.ExactLower
import Networks.ExactRows
import Networks.ExactBound
import Networks.ExactCuts
import Networks.ExactDigital
import Networks.ExactIdeal

/-!
# One-message relay transfer with positive dyadic auxiliary gains

The theorem is conditional on two physical lemmas. Local coding witnesses
are needed for one packet. For the upper bound, each arbitrary expected-
power code must supply the three cut estimates and associated row laws.
Neither an achievable relay rate nor an upper bound on capacity is an input.
-/

noncomputable section
namespace Networks.Exact
open Set

variable {k : ℕ} {T C₀ K : ℝ}

/-- Converse interface for the actual channel. All terms in its profile
are normalized by the block length. The J coordinate groups W and J. -/
def ConverseInput (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ c : RelayCode (Node k (Fin k)) n, (channel H G g).average c →
    ∃ p ∈ Icc (0 : ℝ) 1, ∃ (P : Accounting.Profile (Accounting.Obs k k)) (T₁ : ℝ),
      PhysicalAccounts H n P (D G.e) (D G.dg) (D G.b) (j G.l p) (f G.l G.mu p)
        ((channel H G g).messageInfo c / (n : ℝ) - D g) T₁

/-- This transfer uses the same fixed gains in both directions. -/
theorem capacity_eq (A : Calibration k T C₀ K) (H : ScalarIC (Fin k)) (G : Gains k (Fin k))
    (g : ℚ) (r : Fin k → ℝ) (hm : Matched A G) (hp : ∀ i, H.power i = 1)
    (hr : r ∈ H.region) (hrT : ∀ i, 0 < r i ∧ r i < 3*T/4)
    (hC : |(∑ i, r i) - C₀| < A.radius) (hprice : H.DependencePrice (∑ i, r i) K)
    (hlocal : LowerInput H G g r (A.p (∑ i, r i))) (hcon : ConverseInput H G g) :
    (channel H G g).capacity = A.U (∑ i, r i) + D g ∧
    (channel H G g).averageCapacity = A.U (∑ i, r i) + D g := by
  have hlo := lower A H G g r hm hp hr hrT hC hlocal
  have hstar : A.p (∑ i, r i) ∈ Icc (0 : ℝ) (2/3) :=
    ⟨(A.power hC).1.le, (A.split hC).1.2.le⟩
  apply capacity_eq_of_accounts (channel H G g) A.hk A.hK A.l_pos A.u_pos A.slope
    hstar (A.split hC).2.1 hlo
  intro n hn c hc
  obtain ⟨p, hp', P, T₁, hP⟩ := hcon n hn c hc
  rw [hm.e, hm.dg, hm.b, hm.l, hm.u] at hP
  exact ⟨p, hp', P, T₁, hP.toInputs hn hprice⟩

/-- The physical assertions left to prove for one calibrated core.
Only the auxiliary gains may depend on the core, branch and operating point. -/
def PhysicalRealization (A : Calibration k T C₀ K) (H : ScalarIC (Fin k))
    (r : Fin k → ℝ) (g : ℚ) : Prop :=
  ∃ G : Gains k (Fin k), G.PositiveDyadic ∧ Matched A G ∧
    LowerInput H G g r (A.p (∑ i, r i)) ∧ ConverseInput H G g

/-- The outstanding physical lemmas. For sufficiently well separated
digital transmissions the one-packet receiver construction must work.
Each arbitrary code must also give a joint observation profile satisfying
the stated information identities. The separation may depend on the
target, but neither it nor the corresponding gains vary with code length. -/
def ReceiverProofs (A : Calibration k T C₀ K) (H : ScalarIC (Fin k))
    (r : Fin k → ℝ) (g : ℚ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ G : Gains k (Fin k), G.PositiveDyadic → Matched A G →
    DigitalGains H G g δ 2 →
    LowerInput H G g r (A.p (∑ i, r i)) ∧
    ∀ n : ℕ, 0 < n → ∀ c : RelayCode (Node k (Fin k)) n, (channel H G g).average c →
      ∃ (P : Accounting.Profile (Accounting.Obs k k)) (T₁ : ℝ), ObservationFacts H G g c P T₁

/-- Select all large gains and derive the Gaussian estimates on actual
transmissions before invoking the abstract accounting argument. -/
theorem physical_of_receivers (A : Calibration k T C₀ K) (H : ScalarIC (Fin k))
    (r : Fin k → ℝ) (g : ℚ) (hs : T < 1 / (40 * (k : ℝ)))
    (h : ReceiverProofs A H r g) : PhysicalRealization A H r g := by
  obtain ⟨δ, hδ, hrec⟩ := h
  obtain ⟨G, hG, hm, hdig⟩ := exists_digital_gains A H g (R := 2) hδ
  obtain ⟨hlower, hf⟩ := hrec G hG hm hdig
  refine ⟨G, hG, hm, hlower, ?_⟩
  intro n hn c hp
  obtain ⟨P, T₁, hfacts⟩ := hf n hn c hp
  have hl : 0 < (G.l : ℝ) := by rw [hm.l]; exact A.l_pos
  have hu : 0 < (G.mu : ℝ) := by rw [hm.u]; exact A.u_pos
  have hd : (G.dg : ℝ)^2 ≤ 1 := by rw [hm.dg]; exact A.dg_sq_le_one hs
  obtain ⟨p, hp', hP⟩ := physical_accounts H G g c hn hp hl hu hd hfacts
  exact ⟨p, hp', P, T₁, hP⟩

/-- The five small gains, the response and its radius can be fixed using
only k, T, C₀ and the price bound K. The relay model uses rational gains.
For g = 0 the two branch vertices are isolated. -/
theorem exact_transfer (hk : 0 < k) (hT : 0 < T) (hs : T < 1 / (40 * (k : ℝ)))
    (hc : 0 ≤ C₀) (hcs : C₀ ≤ 3 * (k : ℝ) * T / 4) (hK : 0 ≤ K) :
    ∃ A : Calibration k T C₀ K, 0 < A.radius ∧
      (∀ C : ℝ, |C - C₀| < A.radius →
        AnalyticAt ℝ A.U C ∧ 0 < deriv A.U C ∧ 0 < A.U C ∧ A.U C < 6 * (k : ℝ)^2 * T ∧
        (IsComputableReal (A.U C) ↔ IsComputableReal C)) ∧
      ∀ (H : ScalarIC (Fin k)) (r : Fin k → ℝ) (g : ℚ),
        (∀ i, H.power i = 1) → r ∈ H.region → (∀ i, 0 < r i ∧ r i < 3*T/4) →
        |(∑ i, r i) - C₀| < A.radius → H.DependencePrice (∑ i, r i) K →
        ReceiverProofs A H r g →
        ∃ G : Gains k (Fin k), G.PositiveDyadic ∧ Matched A G ∧
          (channel H G g).capacity = A.U (∑ i, r i) + D g ∧
          (channel H G g).averageCapacity = A.U (∑ i, r i) + D g ∧
          (IsComputableReal (channel H G g).capacity ↔ IsComputableReal H.sumCapacity) := by
  obtain ⟨A⟩ := exists_calibration hk hT hs hc hcs hK
  refine ⟨A, A.radius_pos, fun C h => ⟨A.analyticAt_U h, A.deriv_U_pos h,
    (A.U_size h).1, (A.U_size h).2, A.U_computable_iff h⟩, ?_⟩
  intro H r g hp hr hrT hC hprice hphys
  obtain ⟨G, hd, hm, hlocal, hcon⟩ := physical_of_receivers A H r g hs hphys
  obtain ⟨hcap, havg⟩ := capacity_eq A H G g r hm hp hr hrT hC hprice hlocal hcon
  refine ⟨G, hd, hm, hcap, havg, ?_⟩
  rw [hcap, H.sumCapacity_eq_of_price hr hprice]
  have hg := D_computable (IsComputableReal.ratCast g)
  constructor
  · intro h
    apply (A.U_computable_iff hC).mp
    simpa only [add_sub_cancel_right] using h.sub hg
  · exact fun h => ((A.U_computable_iff hC).mpr h).add hg

end Networks.Exact

#print axioms Networks.Exact.exact_transfer
#print axioms Networks.Exact.channel_support
