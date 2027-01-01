import Networks.ExactLocalAPI
import Networks.AWGN

/-! Gaussian point-to-point links and the uniform rate margin for the common
link after rounding the parity length. -/

noncomputable section
namespace Networks.Exact

open MeasureTheory ProbabilityTheory Letters Letters.Channel

variable {k n : ℕ} {L : PacketLengths k}

abbrev ExactLaw (M : Type) [Fintype M] [MeasurableSpace M] (n : ℕ) :=
  (Fano.uniform M).prod (stdGaussian (Space n))

theorem analog_link_books {g r ε : ℝ} (hr : r < D g) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
      ∀ {M α : Type} [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
        [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (a : M → α),
        Real.log (Fintype.card α : ℝ) / n ≤ r →
        ∃ B : AnalogLink α n, (ExactLaw M n).real (linkMiss B g a) ≤ ε := by
  obtain ⟨N, hN⟩ := Parity.awgn_books (g := g) (p := 1) (r := r) zero_lt_one
    (by simpa only [D, mul_one] using hr) hε
  refine ⟨N, ?_⟩
  intro n hn hNn M α _ _ _ _ _ _ _ _ a ha
  obtain ⟨x, d, hx, hm, he⟩ := hN n hn hNn a ha
  exact ⟨⟨⟨x, by simpa only [mul_one] using hx⟩, ⟨d, hm⟩⟩, he⟩

theorem branch_link_books {g z ε : ℝ} (hz : 0 ≤ z) (hg : z = 0 ∨ z < D g) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
      ∀ {M : Type} [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
        (a : M → PayloadBits (floorPayloadLength n z)),
        ∃ B : AnalogLink (PayloadBits (floorPayloadLength n z)) n,
          (ExactLaw M n).real (linkMiss B g a) ≤ ε := by
  rcases hg with rfl | hg
  · refine ⟨0, ?_⟩
    intro n _ _ M _ _ _ _ a
    let B : AnalogLink (PayloadBits (floorPayloadLength n 0)) n :=
      ⟨⟨fun _ => 0, by simp⟩, ⟨fun _ => 0, measurable_const⟩⟩
    have hlen : floorPayloadLength n 0 = 0 := by simp [floorPayloadLength]
    have hbad : linkMiss B g a = ∅ := by
      ext w
      refine iff_of_false (fun hw => hw ?_) (Set.notMem_empty w)
      funext i
      exact Fin.elim0 (Fin.cast hlen i)
    exact ⟨B, by simpa only [hbad, measureReal_empty] using hε.le⟩
  · obtain ⟨N, hN⟩ := analog_link_books hg hε
    refine ⟨N, ?_⟩
    intro n hn hNn M _ _ _ _ a
    apply hN n hn hNn a
    rw [payloadRate_log_card (card_payloadBits (floorPayloadLength n z))]
    exact (floorPayloadLength_bounds hn hz).2

theorem PacketFits.private_le_parity {a d J Q w : ℝ} {r : Fin k → ℝ}
    (h : PacketFits L n a d r J Q w) : L.privateLen ≤ L.parityLen := by
  have hp := h.prefix_pos
  change 0 < L.parityLen - L.privateLen at hp
  omega

/-- At fixed backoff, the rate of the W index is eventually bounded away
from its capacity. The loss of one bit per column controls the only
rounding error that can increase the rate. -/
theorem round_common_rate_le {a d J Q w s : ℝ} {r : Fin k → ℝ}
    (hd : 0 ≤ d) (hQ : 0 ≤ Q) (hw₀ : 0 < w)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ d)
    (hw : w = (k : ℝ) * d - ∑ i, r i + Q) (hs : 0 < s) (hs₁ : s < 1) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
      let L := roundPacket n s a d r J Q
      L.privateLen ≤ L.parityLen → payloadRate n L.commonLen ≤ (s*w + w)/2 := by
  let t := (1-s)*w/2
  have ht : 0 < t := div_pos (mul_pos (sub_pos.mpr hs₁) hw₀) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) * Real.log 2 / t)
  refine ⟨N, fun n hn hNn hL => ?_⟩
  let P := roundPacket n s a d r J Q
  change payloadRate n P.commonLen ≤ _
  rw [P.commonLen_eq hL, payloadRate_add]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : (k : ℝ) * (Real.log 2 / (n : ℝ)) ≤ t := by
    rw [← mul_div_assoc, div_le_iff₀ hnR, mul_comm t]
    exact ((div_lt_iff₀ ht).mp (hN.trans_le (by exact_mod_cast hNn))).le
  have hParity := floorParityRate_error hn (mul_nonneg hs.le hd)
    (fun i => mul_nonneg hs.le (hr i).1)
    (fun i => mul_le_mul_of_nonneg_left (hr i).2 hs.le)
  change |payloadRate n P.parityLen - ((k : ℝ)*(s*d) - ∑ i, s*r i)| ≤ _ at hParity
  rw [abs_le, ← Finset.mul_sum] at hParity
  have hFresh : payloadRate n P.freshLen ≤ s*Q :=
    (floorPayloadLength_bounds hn (mul_nonneg hs.le hQ)).2
  have hws := congrArg (fun x : ℝ => s*x) hw
  dsimp [t] at hb
  linarith only [hParity.2, hb, hFresh, hws]

end Networks.Exact
