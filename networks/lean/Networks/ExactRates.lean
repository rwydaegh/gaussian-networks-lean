import Networks.Payload

/-!
# Integer packet lengths for the exact relay construction

All rates are in nats per channel use. Every column uses the same core and
extra lengths in each row. The private word P and fresh word M₁ have
identical lengths, so their XOR consumes one private codebook index.
-/

noncomputable section

namespace Networks.Exact

open Finset
open scoped BigOperators

structure PacketLengths (k : ℕ) where
  a : ℕ
  d : ℕ
  core : Fin k → ℕ
  privateLen : ℕ
  freshLen : ℕ

namespace PacketLengths

variable {k : ℕ} (L : PacketLengths k)

/-- F concatenates the XOR of the extra words in each column. -/
def parityLen : ℕ := ∑ i, (L.d - L.core i)

/-- F₁ has the same length as M₁. F₀ occupies the rest of F. -/
def commonPrefixLen : ℕ := L.parityLen - L.privateLen

/-- The common index consists of F₀, M₁, and Q. -/
def commonLen : ℕ := L.commonPrefixLen + L.privateLen + L.freshLen

theorem commonLen_eq (h : L.privateLen ≤ L.parityLen) :
    L.commonLen = L.parityLen + L.freshLen := by
  rw [commonLen, commonPrefixLen, Nat.sub_add_cancel h]

/-- The independent payload contains the whole array and both fresh words. -/
def messageLen (m : ℕ) : ℕ := m * k * (L.a + L.d) + (L.privateLen + L.freshLen)

end PacketLengths

/-- Back off all real rates by a common factor before flooring. This also
backs off the real parity and common-link targets by that factor. -/
def roundPacket {k : ℕ} (n : ℕ) (s a d : ℝ) (c : Fin k → ℝ) (J Q : ℝ) :
    PacketLengths k where
  a := floorPayloadLength n (s * a)
  d := floorPayloadLength n (s * d)
  core := fun i => floorPayloadLength n (s * c i)
  privateLen := floorPayloadLength n (s * J)
  freshLen := floorPayloadLength n (s * Q)

/-- The integer side constraints and strict capacity inequalities needed by
the packet. F₀ has positive length. -/
structure PacketFits {k : ℕ} (L : PacketLengths k) (n : ℕ)
    (a d : ℝ) (c : Fin k → ℝ) (J Q w : ℝ) : Prop where
  block_pos : 0 < n
  core_le_a : ∀ i, L.core i ≤ L.a
  core_le_d : ∀ i, L.core i ≤ L.d
  core_rate_lt : ∀ i, payloadRate n (L.core i) < c i
  a_lt : payloadRate n L.a < a
  d_lt : payloadRate n L.d < d
  prefix_pos : 0 < L.commonPrefixLen
  private_lt : payloadRate n L.privateLen < J
  fresh_lt : payloadRate n L.freshLen < Q
  common_lt : payloadRate n L.commonLen < w

private theorem eventually_bitRate_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧ Real.log 2 / (n : ℝ) < ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have h : Real.log 2 / ε < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hnR : 0 < (n : ℝ) := (div_pos hlog hε).trans h
  exact ⟨by exact_mod_cast hnR, (div_lt_iff₀ hnR).2 (by
    simpa [mul_comm] using (div_lt_iff₀ hε).1 h)⟩

/-- A fixed positive backoff leaves simultaneous strict slack at every link
for all sufficiently large block lengths. The common link sees the parity
rounding error and the Q rate, because F₀ and M₁ together have the length of F. -/
theorem roundPacket_eventually_fits {k : ℕ} {a d J Q w s : ℝ} {c : Fin k → ℝ}
    (ha : 0 < a) (hd : 0 < d) (hc : ∀ i, 0 < c i ∧ c i ≤ a ∧ c i ≤ d)
    (hJ : 0 < J) (hQ : 0 < Q) (hJgap : J < (k : ℝ) * d - ∑ i, c i)
    (hw : w = (k : ℝ) * d - (∑ i, c i) + Q) (hs : 0 < s) (hs₁ : s < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → PacketFits (roundPacket n s a d c J Q) n a d c J Q w := by
  let G := (k : ℝ) * d - ∑ i, c i
  have hwpos : 0 < w := by linarith only [hJgap, hJ, hQ, hw]
  have hGscaled : (k : ℝ) * (s * d) - (∑ i, s * c i) = s * G := by
    rw [← Finset.mul_sum]
    dsimp [G]
    ring
  let margin := min (s * (G - J)) ((1 - s) * w)
  have margin_pos : 0 < margin :=
    lt_min (mul_pos hs (sub_pos.mpr hJgap)) (mul_pos (sub_pos.mpr hs₁) hwpos)
  obtain ⟨N, hN⟩ := eventually_bitRate_lt (div_pos margin_pos (show 0 < (k : ℝ) + 1 by positivity))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hnPos, he⟩ := hN n hn
  let e := Real.log 2 / (n : ℝ)
  have hePos : 0 < e := div_pos (Real.log_pos (by norm_num)) (by exact_mod_cast hnPos)
  have hmargin : (k : ℝ) * e < margin := by
    have h := (lt_div_iff₀ (show 0 < (k : ℝ) + 1 by positivity)).1 he
    change e * ((k : ℝ) + 1) < margin at h
    linarith only [h, hePos]
  let L := roundPacket n s a d c J Q
  have hround {r : ℝ} (hr : 0 < r) : payloadRate n (floorPayloadLength n (s * r)) < r :=
    (floorPayloadLength_bounds hnPos (mul_nonneg hs.le hr.le)).2.trans_lt
      (by simpa using mul_lt_mul_of_pos_right hs₁ hr)
  have hParity := floorParityRate_error hnPos (mul_nonneg hs.le hd.le)
    (fun i => mul_nonneg hs.le (hc i).1.le)
    (fun i => mul_le_mul_of_nonneg_left (hc i).2.2 hs.le)
  change |payloadRate n L.parityLen - ((k : ℝ) * (s * d) - ∑ i, s * c i)| ≤ (k : ℝ) * e at hParity
  rw [hGscaled, abs_le] at hParity
  have hP : payloadRate n L.privateLen ≤ s * J :=
    (floorPayloadLength_bounds hnPos (mul_nonneg hs.le hJ.le)).2
  have hQ' : payloadRate n L.freshLen ≤ s * Q :=
    (floorPayloadLength_bounds hnPos (mul_nonneg hs.le hQ.le)).2
  have hp_lt : L.privateLen < L.parityLen := by
    have hm := hmargin.trans_le (min_le_left (s * (G - J)) ((1 - s) * w))
    have hp : payloadRate n L.privateLen < payloadRate n L.parityLen := by
      linarith only [hParity.1, hm, hP]
    by_contra! h
    have hreal : (L.parityLen : ℝ) ≤ L.privateLen := by exact_mod_cast h
    have hle : payloadRate n L.parityLen ≤ payloadRate n L.privateLen := by
      unfold payloadRate
      gcongr
    exact (not_le_of_gt hp hle)
  change PacketFits L n a d c J Q w
  refine ⟨hnPos, fun i => floorPayloadLength_mono _ (mul_le_mul_of_nonneg_left (hc i).2.1 hs.le),
    fun i => floorPayloadLength_mono _ (mul_le_mul_of_nonneg_left (hc i).2.2 hs.le),
    fun i => hround (hc i).1, hround ha, hround hd, Nat.sub_pos_of_lt hp_lt,
    hround hJ, hround hQ, ?_⟩
  rw [L.commonLen_eq hp_lt.le, payloadRate_add]
  have hm := hmargin.trans_le (min_le_right (s * (G - J)) ((1 - s) * w))
  change w = G + Q at hw
  linarith only [hParity.2, hm, hQ', congrArg (fun x : ℝ => s * x) hw]

/-- A fixed backed-off real core target bounds every rounded core length. -/
theorem roundPacket_core_rate_le {k n : ℕ} {a d J Q s : ℝ} {c : Fin k → ℝ}
    (hn : 0 < n) (hs : 0 ≤ s) (hc : ∀ i, 0 ≤ c i) (i : Fin k) :
    payloadRate n ((roundPacket n s a d c J Q).core i) ≤ s * c i :=
  (floorPayloadLength_bounds hn (mul_nonneg hs (hc i))).2

/-- The achieved sum loses at most one bit per rounded component per block
relative to the backed-off target. -/
theorem roundPacket_rate_bounds {k n : ℕ} (m : ℕ) {a d J Q s : ℝ} (c : Fin k → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hd : 0 ≤ d) (hJ : 0 ≤ J) (hQ : 0 ≤ Q) (hs : 0 ≤ s) :
    let cells := (m : ℝ) * (k : ℝ)
    let R := cells * (a + d) + J + Q
    let L := roundPacket n s a d c J Q
    s * R - (2 * cells + 2) * (Real.log 2 / (n : ℝ)) ≤ payloadRate n (L.messageLen m) ∧
      payloadRate n (L.messageLen m) ≤ s * R := by
  dsimp only
  rw [PacketLengths.messageLen, payloadRate_add, payloadRate_mul, payloadRate_add, payloadRate_add]
  push_cast
  let cells := (m : ℝ) * (k : ℝ)
  let L := roundPacket n s a d c J Q
  let e := Real.log 2 / (n : ℝ)
  have hcells : 0 ≤ cells := by positivity
  obtain ⟨hAlo, hAhi⟩ := floorPayloadLength_bounds hn (mul_nonneg hs ha)
  obtain ⟨hDlo, hDhi⟩ := floorPayloadLength_bounds hn (mul_nonneg hs hd)
  have hP : s * J - e < payloadRate n L.privateLen ∧ payloadRate n L.privateLen ≤ s * J :=
    floorPayloadLength_bounds hn (mul_nonneg hs hJ)
  have hQ' : s * Q - e < payloadRate n L.freshLen ∧ payloadRate n L.freshLen ≤ s * Q :=
    floorPayloadLength_bounds hn (mul_nonneg hs hQ)
  change s * (cells * (a + d) + J + Q) - (2 * cells + 2) * e ≤
        cells * (payloadRate n L.a + payloadRate n L.d) + (payloadRate n L.privateLen + payloadRate n L.freshLen) ∧
      cells * (payloadRate n L.a + payloadRate n L.d) + (payloadRate n L.privateLen + payloadRate n L.freshLen) ≤
        s * (cells * (a + d) + J + Q)
  have hlo : cells * ((s * a - e) + (s * d - e)) ≤
      cells * (payloadRate n L.a + payloadRate n L.d) :=
    mul_le_mul_of_nonneg_left (add_le_add hAlo.le hDlo.le) hcells
  have hhi : cells * (payloadRate n L.a + payloadRate n L.d) ≤ cells * (s * a + s * d) :=
    mul_le_mul_of_nonneg_left (add_le_add hAhi hDhi) hcells
  constructor
  · linarith only [hlo, hP.1, hQ'.1]
  · linarith only [hhi, hP.2, hQ'.2]

/-- Every rate tolerance admits fixed backed-off core targets and a single
length threshold for feasibility and approximation to S + J + Q. -/
theorem exists_roundPacket_approx {k : ℕ} (m : ℕ) {a d J Q w ε : ℝ} {c : Fin k → ℝ}
    (ha : 0 < a) (hd : 0 < d) (hc : ∀ i, 0 < c i ∧ c i ≤ a ∧ c i ≤ d)
    (hJ : 0 < J) (hQ : 0 < Q) (hJgap : J < (k : ℝ) * d - ∑ i, c i)
    (hw : w = (k : ℝ) * d - (∑ i, c i) + Q) (hε : 0 < ε) :
    let R := (m : ℝ) * (k : ℝ) * (a + d) + J + Q
    ∃ (s : ℝ) (N : ℕ), 0 < s ∧ s < 1 ∧
      (∀ i, 0 < s * c i ∧ s * c i < c i) ∧
      ∀ n : ℕ, N ≤ n →
        let L := roundPacket n s a d c J Q
        PacketFits L n a d c J Q w ∧
          (∀ i, payloadRate n (L.core i) ≤ s * c i) ∧
          R - ε < payloadRate n (L.messageLen m) ∧ payloadRate n (L.messageLen m) ≤ R := by
  dsimp only
  let cells := (m : ℝ) * (k : ℝ)
  let R := cells * (a + d) + J + Q
  have hR : 0 < R := by
    have hc' : 0 ≤ cells * (a + d) := by positivity
    linarith only [hc', hJ, hQ]
  let t := min (1 / 2 : ℝ) (ε / (2 * (R + 1)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht₁ : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let s := 1 - t
  have hs : 0 < s := sub_pos.mpr ht₁
  have hs₁ : s < 1 := sub_lt_self _ ht
  have hsR : R - ε / 2 ≤ s * R := by
    have hb : t * (2 * (R + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    change R - ε / 2 ≤ (1 - t) * R
    linarith only [hb, ht]
  obtain ⟨N₁, hN₁⟩ := roundPacket_eventually_fits ha hd hc hJ hQ hJgap hw hs hs₁
  have hfactor : 0 < 2 * (2 * cells + 2) := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_bitRate_lt (div_pos hε hfactor)
  refine ⟨s, max N₁ N₂, hs, hs₁, fun i => ⟨mul_pos hs (hc i).1, ?_⟩, ?_⟩
  · simpa using mul_lt_mul_of_pos_right hs₁ (hc i).1
  intro n hn
  obtain ⟨hnPos, he⟩ := hN₂ n ((le_max_right _ _).trans hn)
  have hfit := hN₁ n ((le_max_left _ _).trans hn)
  have hround := roundPacket_rate_bounds m c hnPos ha.le hd.le hJ.le hQ.le hs.le
  have herror := (lt_div_iff₀ hfactor).mp he
  let L := roundPacket n s a d c J Q
  have hlo : s * R - (2 * cells + 2) * (Real.log 2 / (n : ℝ)) ≤ payloadRate n (L.messageLen m) :=
    hround.1
  have hhi : payloadRate n (L.messageLen m) ≤ s * R := hround.2
  change _ ∧ _ ∧ R - ε < payloadRate n (L.messageLen m) ∧ payloadRate n (L.messageLen m) ≤ R
  exact ⟨hfit, roundPacket_core_rate_le hnPos hs.le (fun i => (hc i).1.le),
    by linarith only [hsR, hlo, herror], hhi.trans (by simpa using mul_le_mul_of_nonneg_right hs₁.le hR.le)⟩

end Networks.Exact
