import Networks.ExactAnalogLaw
import Networks.ExactLower
import Networks.ExactPairBooks

/-! Construction of the analogue local coding data at a fixed backoff. -/

noncomputable section
namespace Networks.Exact

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Operational

variable {k : ℕ}

private theorem positive_link_capacity {x : ℝ} (hx : 0 < x) : 0 < D x :=
  div_pos (Real.log_pos (by linarith only [sq_pos_of_pos hx])) (by norm_num)

private theorem positive_private_rate {l p : ℝ} (hl : 0 < l) (hp : 0 < p) :
    0 < j l p :=
  div_pos (Real.log_pos (by linarith only [mul_pos (sq_pos_of_pos hl) hp])) (by norm_num)

private theorem backed_rate_lt {s R : ℝ} (hs : s < 1) (hR : 0 < R) : s*R < R := by
  simpa only [one_mul] using mul_lt_mul_of_pos_right hs hR

set_option maxHeartbeats 600000 in
/-- At fixed backoff, the exact packet has peak-limited local books for the
ordinary and superposed links. The core retains its given joint error and
each receiver uses the same standard Gaussian norm-tail bound. -/
theorem exists_analog_books (H : ScalarIC (Fin k)) (G : Gains k (Fin k))
    (g : ℚ) (r : Fin k → ℝ) (p : ℝ)
    (he : 0 < (G.e : ℝ)) (hd : 0 < (G.dg : ℝ)) (hb : 0 < (G.b : ℝ))
    (hl : 0 < (G.l : ℝ)) (hu : 0 < (G.mu : ℝ)) (hp : 0 < p) (hp₁ : p < 1)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ D G.dg)
    (hw : D G.b = (k : ℝ) * D G.dg - ∑ i, r i + (f G.l G.mu p - j G.l p))
    (s z δ : ℝ) (hs : 0 < s) (hs₁ : s < 1) (hz : 0 ≤ z)
    (hz' : z = 0 ∨ z < D g) (hδ : 0 < δ) :
    let a := D G.e
    let d := D G.dg
    let J := j G.l p
    let Q := f G.l G.mu p - J
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ n : ℕ, 0 < n → N ≤ n →
      let L := roundPacket n s a d r J Q
      ∀ hfit : PacketFits L n a d r J Q (D G.b),
      ∀ v : Fin k → User n, (∀ i, (v i).energy 1) →
        (∀ i, Fintype.card (v i).M = 2 ^ L.core i) → H.jointError v ≤ η →
        ∃ B : AnalogBooks k n L (floorPayloadLength n z),
          (∀ i, (ExactLaw (Packet L (floorPayloadLength n z)) n).real
            (B.event H G g hfit.private_le_parity i) ≤ δ / 2) ∧
          (stdGaussian (Space n)).real {z | ¬ ‖z‖ ≤ 2 * Real.sqrt n} ≤ δ / 2 := by
  dsimp only
  let a := D G.e
  let d := D G.dg
  let w := D G.b
  let J := j G.l p
  let Q := f G.l G.mu p - J
  have ha₀ : 0 < a := positive_link_capacity he
  have hd₀ : 0 < d := positive_link_capacity hd
  have hw₀ : 0 < w := positive_link_capacity hb
  have hJ : 0 < J := positive_private_rate hl hp
  have hQ : 0 < Q := sub_pos.mpr (private_lt_total hl hu ⟨hp.le, hp₁.le⟩)
  have heps : 0 < δ / 2 := half_pos hδ
  obtain ⟨N₁, hN₁⟩ := analog_link_books (g := G.e) (backed_rate_lt hs₁ ha₀) heps
  obtain ⟨N₂, hN₂⟩ := analog_link_books (g := G.dg) (backed_rate_lt hs₁ hd₀) heps
  have hW : (s*w + w)/2 < w := by linarith only [backed_rate_lt hs₁ hw₀]
  obtain ⟨N₃, hN₃⟩ := analog_link_books (g := G.b) hW heps
  obtain ⟨N₄, hN₄⟩ := round_common_rate_le (a := a) (J := J) hd₀.le hQ.le hw₀ hr hw hs hs₁
  obtain ⟨N₅, hN₅⟩ := branch_link_books hz hz' heps
  obtain ⟨N₆, hN₆⟩ := exact_pair_books hl hu hp hp₁
    (backed_rate_lt hs₁ hJ) (backed_rate_lt hs₁ hQ) heps
  obtain ⟨N₇, hN₇⟩ := Parity.noise_tail heps
  refine ⟨δ/2, max N₁ (max N₂ (max N₃ (max N₄ (max N₅ (max N₆ N₇))))), heps, ?_⟩
  intro n hn hN hfit v hv hcard herr
  let L := roundPacket n s a d r J Q
  let b := floorPayloadLength n z
  let M := Packet L b
  let h := hfit.private_le_parity
  have hA : payloadRate n L.a ≤ s*a :=
    (floorPayloadLength_bounds hn (mul_nonneg hs.le ha₀.le)).2
  have hD : payloadRate n L.d ≤ s*d :=
    (floorPayloadLength_bounds hn (mul_nonneg hs.le hd₀.le)).2
  have hP : payloadRate n L.privateLen ≤ s*J :=
    (floorPayloadLength_bounds hn (mul_nonneg hs.le hJ.le)).2
  have hF : payloadRate n L.freshLen ≤ s*Q :=
    (floorPayloadLength_bounds hn (mul_nonneg hs.le hQ.le)).2
  have h₁ : N₁ ≤ n := by omega
  have h₂ : N₂ ≤ n := by omega
  have h₃ : N₃ ≤ n := by omega
  have h₄ : N₄ ≤ n := by omega
  have h₅ : N₅ ≤ n := by omega
  have h₆ : N₆ ≤ n := by omega
  have h₇ : N₇ ≤ n := by omega
  choose ga ega using fun t i =>
    hN₁ n hn h₁ (fun x : M => (x.1.1 t i).1)
      ((payloadRate_log_card (card_payloadPair L.a (L.core i) (hfit.core_le_a i)).1).le.trans hA)
  choose gb egb using fun t i =>
    hN₂ n hn h₂ (fun x : M => (x.1.1 t i).2)
      ((payloadRate_log_card (card_payloadPair L.d (L.core i) (hfit.core_le_d i)).2).le.trans hD)
  choose cd ecd using fun t i =>
    hN₂ n hn h₂ (fun x : M => packetCoherent x t i)
      ((payloadRate_log_card (card_payloadPair L.d (L.core i) (hfit.core_le_d i)).1).le.trans hD)
  choose lb elb using fun t i =>
    hN₁ n hn h₁ (fun x : M => packetBypass x t i)
      ((payloadRate_log_card (card_payloadPair L.a (L.core i) (hfit.core_le_a i)).2).le.trans hA)
  obtain ⟨com, ecom⟩ := hN₃ n hn h₃ (packetCommon h : M → L.Common)
    ((payloadRate_log_card L.card_common).le.trans (hN₄ n hn h₄ h))
  obtain ⟨br, ebr⟩ := hN₅ n hn h₅ (Prod.snd : M → PayloadBits b)
  obtain ⟨X', Y', decJ', decZ', hpX, hpY, hmJ, hmZ, eJ, eZ⟩ :=
    hN₆ n hn h₆
      ((payloadRate_log_card (card_payloadBits L.privateLen)).le.trans hP)
      ((payloadRate_log_card (card_payloadBits L.freshLen)).le.trans hF)
  let X : Parity.Tx (PairIndex L) n := ⟨X', hpX⟩
  let Y : Parity.Tx (PayloadBits L.freshLen) n := ⟨Y', hpY⟩
  let decJ : JointRx (PayloadBits L.freshLen × Space n) (PayloadBits L.privateLen) :=
    ⟨decJ', hmJ⟩
  let decZ : Parity.Rx (PairIndex L) n := ⟨decZ', hmZ⟩
  obtain ⟨enc, dec, ecore⟩ := analog_ideal_core (L := L) (b := b) H v hv hcard
  let B : AnalogBooks k n L b := ⟨ga, gb, com, cd, lb, br, X, Y, decJ, decZ, enc, dec⟩
  refine ⟨B, ?_, hN₇ n h₇⟩
  rintro (_ | i)
  · simpa only [AnalogBooks.event, measureReal_empty] using heps.le
  cases i with
  | A t i => exact ega t i
  | B t i => exact egb t i
  | W => exact ecom
  | J => exact (jointMiss_packet h X decJ G.l).le.trans eJ
  | Z => exact (pairMiss_packet h X Y decZ G.l G.mu).le.trans eZ
  | U t i => exact (ecore t i).trans herr
  | D t i => exact ecd t i
  | Lout t i => exact elb t i
  | branch => exact ebr
  | _ => simpa only [AnalogBooks.event, measureReal_empty] using heps.le

end Networks.Exact

#print axioms Networks.Exact.exists_analog_books
