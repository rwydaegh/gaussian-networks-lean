import Networks.ExactPipeline
import Networks.ExactCore
import Networks.ExactIdeal
import Networks.ExactCalibration

/-!
The local coding interface asks for one-packet relay maps and receiver
tests. The proof below chooses the operating rates, core alphabet sizes,
number of packets and block length and constructs a strictly causal code.
-/

noncomputable section
namespace Networks.Exact
open Letters.Operational

variable {k : ℕ} {T C₀ K : ℝ}

theorem D_nonneg (g : ℝ) : 0 ≤ D g :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) (by norm_num)

theorem private_lt_total {l u p : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : j l p < f l u p := by
  have hp0 := hp.1
  unfold j f
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.log_lt_log (by positivity)
  have hc : 0 ≤ 2 * l * u * Real.sqrt (1-p) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hp.2 (sq_nonneg l), sq_pos_of_pos hu, hc]

/-- At fixed backoff, the only missing local coding witnesses are maps on
seven scalar observation blocks and exceptional sets for each receiver.
The alphabet is the array and the two fresh indices, plus the branch bits. -/
def LocalCoding (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
    (n : ℕ) (L : PacketLengths k) (branch : ℕ) (δ : ℝ) : Prop :=
  ∃ P : Pipeline (Node k (Fin k)) (L.Message k × PayloadBits branch) n,
    P.delay = packetOffset ∧ Nonempty (P.Local (channel H G g) δ)

/-- The gains G are fixed before all backoffs, local tolerances and block
lengths. The core code is supplied at the same block length. -/
def LowerInput (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
    (r : Fin k → ℝ) (p : ℝ) : Prop :=
  let a := D G.e
  let d := D G.dg
  let J := j G.l p
  let Q := f G.l G.mu p - J
  ∀ s z δ : ℝ, 0 < s → s < 1 → 0 ≤ z → (z = 0 ∨ z < D g) → 0 < δ →
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ n : ℕ, 0 < n → N ≤ n →
      let L := roundPacket n s a d r J Q
      PacketFits L n a d r J Q (D G.b) →
      ∀ v : Fin k → User n, (∀ i, (v i).energy 1) →
        (∀ i, Fintype.card (v i).M = 2 ^ L.core i) → H.jointError v ≤ η →
        LocalCoding H G g n L (floorPayloadLength n z) δ

structure Matched (A : Calibration k T C₀ K) (G : Gains k (Fin k)) : Prop where
  e : G.e = A.e
  dg : G.dg = A.dg
  l : G.l = A.l
  u : G.mu = A.u
  b : G.b = A.b

private theorem branch_approx (g : ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ℝ) (N : ℕ), 0 ≤ z ∧ (z = 0 ∨ z < D g) ∧
      ∀ n : ℕ, 0 < n → N ≤ n → D g - ε / 4 ≤ payloadRate n (floorPayloadLength n z) := by
  let z := max 0 (D g - ε/8)
  have hz : 0 ≤ z := le_max_left _ _
  have hz' : z = 0 ∨ z < D g := by
    rcases le_total (D g - ε / 8) 0 with h | h
    · exact Or.inl (max_eq_left h)
    · exact Or.inr ((max_eq_right h).trans_lt (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / (ε / 8))
  refine ⟨z, N, hz, hz', fun n hn h => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.log 2 / (n : ℝ) < ε / 8 := by
    rw [div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε / 8)).mp
      (hN.trans_le (by exact_mod_cast h))
  have hzlo : D g - ε / 8 ≤ z := le_max_right _ _
  linarith only [hzlo, hlog, (floorPayloadLength_bounds hn hz).1]

set_option maxHeartbeats 1000000 in
theorem lower (A : Calibration k T C₀ K) (H : ScalarIC (Fin k)) (G : Gains k (Fin k))
    (g : ℚ) (r : Fin k → ℝ) (hm : Matched A G) (hp : ∀ i, H.power i = 1)
    (hr : r ∈ H.region) (hrT : ∀ i, 0 < r i ∧ r i < 3*T/4)
    (hC : |(∑ i, r i) - C₀| < A.radius)
    (hlocal : LowerInput H G g r (A.p (∑ i, r i))) :
    (channel H G g).achievable (A.U (∑ i, r i) + D g) := by
  let C := ∑ i, r i
  let a := D A.e
  let d := D A.dg
  let J := j A.l (A.p C)
  let Q := f A.l A.u (A.p C) - J
  have hJ : 0 < J := (A.split hC).2.2.1
  have hQ : 0 < Q := sub_pos.mpr
    (private_lt_total A.l_pos A.u_pos (Set.Ioo_subset_Icc_self (A.power hC)))
  have hgap : J < (k : ℝ) * d - ∑ i, r i := (A.split hC).2.2.2.1
  have hw : D A.b = (k : ℝ) * d - (∑ i, r i) + Q := by
    dsimp [d, Q, J, C]
    linarith only [(A.split hC).2.1]
  have hr' : ∀ i, 0 < r i ∧ r i ≤ a ∧ r i ≤ d := by
    intro i
    have hi : r i < T := by linarith only [(hrT i).2, A.hT]
    exact ⟨(hrT i).1, (hi.trans A.haT.1).le, (hi.trans A.hdT.1).le⟩
  refine ⟨add_nonneg (A.U_size hC).1.le (D_nonneg g), ?_⟩
  intro ε he N
  obtain ⟨b, hb⟩ := pipeline_length (A.U C + D g) he
  let count := (Fintype.card (Fin b × Option (Node k (Fin k)) × Fin 7) : ℝ)
  let δ := ε / (count + 1)
  have hc0 : 0 ≤ count := Nat.cast_nonneg _
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : count * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨s, N₁, hs, hs₁, _, hN₁⟩ := exists_roundPacket_approx k
    (A.hT.trans A.haT.1) (A.hT.trans A.hdT.1) hr' hJ hQ hgap hw
    (show 0 < ε / 4 by positivity)
  obtain ⟨z, N₂, hz, hz', hN₂⟩ := branch_approx g he
  unfold LowerInput at hlocal
  rw [hm.e, hm.dg, hm.l, hm.u, hm.b] at hlocal
  obtain ⟨η, N₃, hη, hN₃⟩ := hlocal s z δ hs hs₁ hz hz' hδ
  obtain ⟨n, hn, hn', v, hv, hsize, herr⟩ :=
    exists_roundPacket_core (a := a) (d := d) (J := J) (Q := Q) H hp hr
      (fun i => (hrT i).1) hs hs₁ hη (max N (max N₁ (max N₂ N₃)))
  obtain ⟨hfit, _, hrate, _⟩ := hN₁ n (by omega)
  obtain ⟨P, _, ⟨L⟩⟩ := hN₃ n hn (by omega) hfit v hv hsize herr
  refine ⟨(b+6)*n, by positivity, le_trans (show N ≤ n by omega)
    (Nat.le_mul_of_pos_left _ (by omega)), P.code b, P.code_peak b, ?_,
    (L.error_le b).trans hδ'⟩
  rw [P.code_rate]
  apply hb
  rw [Fintype.card_prod, PacketLengths.card_message _ _ hfit.core_le_a hfit.core_le_d,
    card_payloadBits, ← pow_add, payloadRate_log_card (by rfl : (2 : ℕ) ^ _ = 2 ^ _),
    payloadRate_add]
  have hzrate := hN₂ n hn (by omega)
  change (k : ℝ)*k*(a+d) + J + Q - ε/4 <
    payloadRate n ((roundPacket n s a d r J Q).messageLen k) at hrate
  have heq : A.U C = (k : ℝ)*k*(a+d) + J + Q := by
    unfold Calibration.U
    dsimp [a, d, Q]
    ring
  rw [heq]
  linarith only [hrate, hzrate]

end Networks.Exact
#print axioms Networks.Exact.lower
