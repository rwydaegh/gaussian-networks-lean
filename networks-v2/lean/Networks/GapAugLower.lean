import Networks.GapAugLowerSuccess

/-! Operational achievability for the direct or bounded-gain augmented network. -/

noncomputable section

namespace Networks.Gap

open Letters Letters.Channel Letters.Operational MeasureTheory
open scoped Classical
open AugLower

/-- The gate sum is achievable with wordwise power ceilings whenever
the unit-power interference core achieves the strictly larger target vector.
The result covers the direct endpoints, the two relay banks, and all
numbers of parallel padding paths.
All rates in the statement are in nats per channel use. -/
theorem augLower {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ScalarIC ι) (h : ι → ℚ) (focus : ι) (m p : ℕ) (c : ι → ℝ)
    (hmBank : m = 0 ∨ m = 2^(Fintype.card ι) + 4)
    (hh : ∀ i, 0 < h i ∧ h i < 1)
    (hm : ∀ i, Real.log (1 + (h i : ℝ)^2) / 2 < c i)
    (hreg : c ∈ C.region) (hUnit : ∀ i, C.power i = 1) :
    (augChannel C h focus m p).achievable (∑ i, Real.log (1 + (h i : ℝ)^2) / 2) := by
  let k := Fintype.card ι
  have hk' : 0 < k := Fintype.card_pos_iff.mpr ⟨focus⟩
  let d := fun i => Real.log (1 + (h i : ℝ)^2) / 2
  let S := ∑ i, d i
  let d₀ := Real.log 2 / 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdpos (i) : 0 < d i := by
    have hg : (0 : ℝ) < h i := by exact_mod_cast (hh i).1
    exact half_pos (Real.log_pos (by nlinarith [sq_pos_of_pos hg]))
  have hdup (i) : d i ≤ d₀ := by
    have hg : (0 : ℝ) < h i := by exact_mod_cast (hh i).1
    have hg' : (h i : ℝ) < 1 := by exact_mod_cast (hh i).2
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg'.le)])) (by norm_num)
  change (augChannel C h focus m p).achievable S
  refine ⟨Finset.sum_nonneg fun i _ => (hdpos i).le, ?_⟩
  intro ε hε N
  obtain ⟨b, hb⟩ := exists_nat_gt (14 * S / ε)
  have hpipe (r : ℝ) (hr : S - ε / 2 ≤ r) :
      S - ε ≤ (b : ℝ) / ((b : ℝ) + 7) * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hε, (div_lt_iff₀ hε).mp hb,
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  let count := (Fintype.card (Fin b × (AugNode m p ι ⊕ ι)) : ℝ)
  let δ := ε / (count + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let backoff := ε / (4 * ((k : ℝ) + 1))
  let r := fun i => max 0 (d i - backoff)
  have hstep : 0 < backoff := by dsimp [backoff]; positivity
  have hr0 (i) : 0 ≤ r i := le_max_left _ _
  have hrd (i) : r i < d i := max_lt (hdpos i) (sub_lt_self _ hstep)
  have hrc (i) : r i < c i := (hrd i).trans (hm i)
  have hsum : S - ε / 4 ≤ ∑ i, r i := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le_max_right 0 (d i - backoff))
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h
    have ht : (k : ℝ) * backoff ≤ ε / 4 := by
      dsimp [backoff]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith only [h, ht]
  obtain ⟨q, hq₀, hq₁⟩ := exists_between (endpointRate_margin hmBank)
  obtain ⟨N₀, hN₀⟩ := endpoint_books hq₁ hδ
  choose N₁ hN₁ using fun i => unit_books (g := (h i : ℝ)) (r := r i) (hrd i) hδ
  obtain ⟨N₂, hN₂⟩ := receiver_rate hk' (show 0 ≤ d₀ from div_nonneg hlog.le (by norm_num))
    (show (k : ℝ) * d₀ < q from hq₀) N₀
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((k : ℝ) * Real.log 2 / (ε / 4))
  obtain ⟨n, hn, hN, v, hv, hcard, herr⟩ := exact_packet_core C hreg hr0 hrc hδ
    (max N (max N₀ (max (Finset.univ.sup N₁) (max N₂ N₃))))
  let a := fun i => floorPayloadLength n (r i)
  have hfloor (i) := floorPayloadLength_bounds hn (hr0 i)
  have hR : Real.log (Fintype.card (Packet a) : ℝ) / (n : ℝ) ≤ q := by
    rw [packetRate]
    refine le_trans (Finset.sum_le_sum (fun i _ => (hfloor i).2.trans ((hrd i).le.trans (hdup i)))) ?_
    simpa using hq₀.le
  have hgate (i) : Real.log (Fintype.card (PayloadBits (a i)) : ℝ) / (n : ℝ) ≤ r i := by
    rw [payloadRate_log_card (card_payloadBits (a i))]
    exact (hfloor i).2
  obtain ⟨src, hsrc⟩ := hN₀ n hn (by omega) (id : Packet a → Packet a) hR
  choose G hG using fun i => hN₁ i n hn
    ((Finset.le_sup (f := N₁) (Finset.mem_univ i)).trans (show (Finset.univ.sup N₁) ≤ n by omega))
    (fun x : Packet a => x i) (hgate i)
  obtain ⟨enc, dec, hcore⟩ := packet_core (a := a) C v (fun i => by simpa [hUnit i] using hv i) hcard
  obtain ⟨hpos, hslot, hrate⟩ := hN₂ n (by omega)
  have hDest (i) : Real.log (Fintype.card (PayloadBits (a i)) : ℝ) / ((n / k : ℕ) : ℝ) ≤ q := by
    have hlog' := (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mp
      ((hgate i).trans ((hrd i).le.trans (hdup i)))
    apply (div_le_iff₀ (by exact_mod_cast hpos : 0 < ((n / k : ℕ) : ℝ))).mpr
    exact (hlog'.trans (by simpa only [mul_comm] using hrate))
  choose Z hZ using fun i => hN₀ (n / k) hpos hslot (fun x : Packet a => x i) (hDest i)
  have hslots : k * (n/k) ≤ n := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n k
  let B : Books a (n/k) n := ⟨src, G, enc, dec, Z⟩
  have hlocal : B.Reliable (m := m) C h δ :=
    ⟨hsrc, hG, fun i => (hcore i).trans herr, hZ⟩
  let Q := B.pipeline (m := m) (p := p) hslots focus
  let H := augChannel C h focus m p
  have hmeas : Measurable Q.decode := B.measurable_decode hslots
  have he := Q.error_le H hmeas (B.bad hslots focus C h)
    (B.measurable_bad hslots focus C h)
    (B.small_bad hslots focus C h hδ.le hlocal)
    (B.success hslots focus C h (b := b))
  refine ⟨(b+7)*n, by positivity, le_trans (show N ≤ n by omega)
    (Nat.le_mul_of_pos_left _ (by omega)), Q.code b hmeas,
    Q.code_peak b hmeas, ?_, he.trans ?_⟩
  · rw [Q.code_rate b hmeas]
    apply hpipe
    rw [packetRate]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hlarge : (N₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N₃ ≤ n by omega)
    have hround : (k : ℝ) * (Real.log 2 / (n : ℝ)) ≤ ε / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hn']
      have ht := (div_lt_iff₀ (show 0 < ε / 4 by positivity)).mp (hN₃.trans_le hlarge)
      linarith only [ht]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hfloor i).1.le)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hs
    linarith only [hs, hsum, hround]
  · change count * δ ≤ ε
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]

end Networks.Gap

#print axioms Networks.Gap.augLower
