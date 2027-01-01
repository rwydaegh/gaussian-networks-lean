import Networks.GapLower
import Networks.GapBankNoise

/-! Local codebooks for the augmented packet schedule. -/

noncomputable section

namespace Networks.Gap.AugLower

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace

theorem packetRate {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (a : ι → ℕ) :
    Real.log (Fintype.card (Packet a) : ℝ) / n = ∑ i, payloadRate n (a i) := by
  rw [← payloadRate_sum]
  apply payloadRate_log_card
  rw [Fintype.card_pi]
  simp_rw [card_payloadBits]
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem packet_core {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {a : ι → ℕ} (C : ScalarIC ι)
    (v : ι → User n) (hv : ∀ i, (v i).energy 1)
    (hcard : ∀ i, Fintype.card (v i).M = 2 ^ a i) :
    ∃ (enc : (i : ι) → Parity.Tx (PayloadBits (a i)) n)
      (dec : (i : ι) → Parity.Rx (PayloadBits (a i)) n),
      ∀ i, ((Fano.uniform (Packet a)).prod (stdGaussian (Space n))).real
        (Parity.AnalogBooks.miss (dec i) (fun x => C.signal (fun j => (enc j).send (x j)) i)
          (fun x => x i)) ≤ C.jointError v := by
  let e (i : ι) : PayloadBits (a i) ≃ (v i).M :=
    Fintype.equivOfCardEq ((card_payloadBits (a i)).trans (hcard i).symm)
  let enc (i : ι) : Parity.Tx (PayloadBits (a i)) n :=
    ⟨fun x => (v i).X (e i x), fun x => by simpa only [mul_one] using hv i (e i x)⟩
  let dec (i : ι) : Parity.Rx (PayloadBits (a i)) n :=
    ⟨(e i).symm ∘ (v i).decode, (measurable_of_finite _).comp (v i).measurable_decode⟩
  have hmsg : MeasurePreserving (fun x : Packet a => fun j => e j (x j))
      (Fano.uniform (Packet a)) (ScalarIC.messages v) := by
    change MeasurePreserving _ (Fano.uniform ((i : ι) → PayloadBits (a i))) _
    rw [uniform_pi_finite]
    refine ⟨measurable_of_finite _, ?_⟩
    rw [ScalarIC.messages, Measure.pi_map_pi
      (fun j => (measurePreserving_uniform_equiv (e j)).measurable.aemeasurable)]
    simp only [MeasurePreserving.map_eq (measurePreserving_uniform_equiv (e _))]
  refine ⟨enc, dec, fun i => ?_⟩
  let Bad : Set (ScalarIC.Messages v × Space n) :=
    {w | (v i).decode (C.signal (fun j => (v j).X (w.1 j)) i + w.2) ≠ w.1 i}
  have hBad : MeasurableSet Bad := by
    have hs : Measurable (fun w : ScalarIC.Messages v => C.signal (fun j => (v j).X (w j)) i) :=
      measurable_of_finite _
    exact (measurableSet_eq_fun
      ((v i).measurable_decode.comp ((hs.comp measurable_fst).add measurable_snd))
      ((measurable_pi_apply i).comp measurable_fst)).compl
  have hLift : MeasurePreserving
      (fun w : Packet a × Space n => (fun j => e j (w.1 j), w.2))
      ((Fano.uniform (Packet a)).prod (stdGaussian (Space n)))
      ((ScalarIC.messages v).prod (stdGaussian (Space n))) :=
    hmsg.prod (MeasurePreserving.id _)
  have hRead : MeasurePreserving (fun w : ScalarIC.Sample v => (w.1, w.2 i))
      (ScalarIC.law v) ((ScalarIC.messages v).prod (stdGaussian (Space n))) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval _ i)
  have heq : Parity.AnalogBooks.miss (dec i)
      (fun (x : Packet a) => C.signal (fun j => (enc j).send (x j)) i) (fun x => x i) =
      (fun w : Packet a × Space n => (fun j => e j (w.1 j), w.2)) ⁻¹' Bad := by
    ext w
    change (e i).symm ((v i).decode _) ≠ _ ↔ (v i).decode _ ≠ e i (w.1 i)
    simp only [ne_eq, Equiv.symm_apply_eq]
    rfl
  rw [heq, hLift.measureReal_preimage hBad.nullMeasurableSet,
    ← hRead.measureReal_preimage hBad.nullMeasurableSet]
  exact measureReal_mono (fun _ hw => ⟨i, hw⟩) (measure_ne_top (ScalarIC.law v) _)


theorem unit_books {r g δ : ℝ} (hr : r < Real.log (1 + g^2) / 2) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
      ∀ {M α : Type} [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
        [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (a : M → α),
        Real.log (Fintype.card α : ℝ) / n ≤ r →
        ∃ L : Parity.UnitLink α n, ((Fano.uniform M).prod (stdGaussian (Space n))).real
          (Parity.AnalogBooks.miss L.rx (fun x => g • L.tx.send (a x)) a) ≤ δ := by
  obtain ⟨N, hN⟩ := Parity.awgn_books (g := g) (p := 1) (r := r) zero_lt_one
    (by simpa only [mul_one] using hr) hδ
  refine ⟨N, ?_⟩
  intro n hn hNn M α _ _ _ _ _ _ _ _ a ha
  obtain ⟨x, d, hx, hm, he⟩ := hN n hn hNn a ha
  exact ⟨⟨⟨x, by simpa only [mul_one] using hx⟩, ⟨d,hm⟩⟩, he⟩

/-- Rounding the equal receiver slots down costs a vanishing fraction
of a block. All slot codes can use active power one. -/
theorem receiver_rate {k : ℕ} (hk : 0 < k) {d q : ℝ} (hd : 0 ≤ d)
    (hq : (k : ℝ) * d < q) (L : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → 0 < n / k ∧ L ≤ n / k ∧ (n : ℝ) * d ≤ (n / k : ℕ) * q := by
  obtain ⟨A, hA⟩ := exists_nat_gt ((k : ℝ) * d / (q - (k : ℝ) * d))
  refine ⟨k * max (max L 1) A, fun n hn => ?_⟩
  have hm : max (max L 1) A ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by rwa [Nat.mul_comm])
  have hL : L ≤ n/k := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have h1 : 1 ≤ n/k := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have ha : (A : ℝ) ≤ ((n/k : ℕ) : ℝ) :=
    Nat.cast_le.mpr ((le_max_right _ _).trans hm)
  have hdiv : 0 < q - (k : ℝ) * d := sub_pos.mpr hq
  have hb := (div_lt_iff₀ hdiv).mp (hA.trans_le ha)
  have hmod := Nat.mod_lt n hk
  have hadd := Nat.mod_add_div n k
  have hr : (n : ℝ) ≤ (k : ℝ) * (n/k : ℕ) + (k : ℝ) := by
    exact_mod_cast (show n ≤ k * (n/k) + k by omega)
  refine ⟨h1, hL, ?_⟩
  nlinarith only [hb, mul_le_mul_of_nonneg_right hr hd]


theorem exact_packet_core {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ScalarIC ι) {c r : ι → ℝ} (hc : c ∈ C.region)
    (hr : ∀ i, 0 ≤ r i) (hcr : ∀ i, r i < c i)
    {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ u : ι → User n,
      (∀ i, (u i).energy (C.power i : ℝ)) ∧
      (∀ i, Fintype.card (u i).M = 2 ^ floorPayloadLength n (r i)) ∧ C.jointError u ≤ ε := by
  let margin : Option ι → ℝ := fun i => i.elim ε (fun j => c j - r j)
  let δ := (Finset.univ : Finset (Option ι)).inf' Finset.univ_nonempty margin
  have hδ_le (i) : δ ≤ margin i := Finset.inf'_le _ (Finset.mem_univ i)
  have hδ : 0 < δ := by
    apply (Finset.lt_inf'_iff _).mpr
    rintro (_ | i) _
    · exact he
    · exact sub_pos.mpr (hcr i)
  obtain ⟨n, hn, hN, u, hu, hrate, herror⟩ := hc.2 δ hδ N
  let s := fun i => 2 ^ floorPayloadLength n (r i)
  have hs_pos (i) : 0 < s i := by positivity
  have hs_le (i) : s i ≤ Fintype.card (u i).M := by
    have hδi : δ ≤ c i - r i := hδ_le (some i)
    have hR : payloadRate n (floorPayloadLength n (r i)) ≤ (u i).rate :=
      (floorPayloadLength_bounds hn (hr i)).2.trans
        ((le_sub_comm.mp hδi).trans (hrate i))
    rw [← payloadRate_log_card (show s i = 2 ^ floorPayloadLength n (r i) from rfl),
      User.rate, div_le_div_iff_of_pos_right (by exact_mod_cast hn : 0 < (n : ℝ)),
      Real.log_le_log_iff (by exact_mod_cast hs_pos i : (0 : ℝ) < s i)
        (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card (u i).M)] at hR
    exact_mod_cast hR
  obtain ⟨v, hv, hsize, herr⟩ := C.restrict_core u s hs_pos hs_le hu
  exact ⟨n, hn, hN, v, hv, hsize, herr.trans (herror.trans (hδ_le none))⟩

/-- The endpoint is either the direct large-gain link or the clipped
two-hop bank. Its tests always expose the final noise word separately. -/
def endpointReceive {m n : ℕ} (g : ℝ) (x : Space n) (z : BankNoise m n) : Space n :=
  if m = 0 then g • x + z.2 else bankReceive x z

def endpointMiss {m n : ℕ} {M A : Type} [MeasurableSpace A] (g : ℝ)
    (rx : Parity.Rx A n) (signal : M → Space n) (label : M → A) :
    Set (M × BankNoise m n) :=
  {w | rx.read (endpointReceive g (signal w.1) w.2) ≠ label w.1}

theorem measurable_endpointMiss {m n : ℕ} {M A : Type}
    [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (g : ℝ)
    (rx : Parity.Rx A n) (signal : M → Space n) (label : M → A) :
    MeasurableSet (endpointMiss (m := m) g rx signal label) := by
  by_cases hm : m = 0
  · have hs : endpointMiss (m := m) g rx signal label =
        (fun w : M × BankNoise m n => (w.1, w.2.2)) ⁻¹'
          Parity.AnalogBooks.miss rx (fun x => g • signal x) label := by
      ext w
      simp only [endpointMiss, endpointReceive, hm, ite_true, Set.mem_ofPred_eq,
        Set.mem_preimage, Parity.AnalogBooks.miss]
    rw [hs]
    exact (Parity.AnalogBooks.measurable_miss _ _ _).preimage
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  · simpa only [endpointMiss, endpointReceive, hm, ite_false, bankMiss] using
      measurable_bankMiss (m := m) rx signal label

def endpointRate (m k : ℕ) : ℝ :=
  if m = 0 then Real.log (1 + (endpointGain k : ℝ)^2) / 2
  else Real.log (1 + (m : ℝ)^2 / (m + 4)) / 2

theorem endpointRate_margin {m k : ℕ} (hm : m = 0 ∨ m = 2^k + 4) :
    (k : ℝ) * (Real.log 2 / 2) < endpointRate m k := by
  rcases hm with hm | hm
  · simpa only [endpointRate, hm, ite_true] using endpoint_rate_margin k
  · have hp : (0 : ℝ) < 2 ^ k := by positivity
    have hm' : (m : ℝ) = 2^k + 4 := by exact_mod_cast hm
    have hx : (2 : ℝ)^k < (m : ℝ)^2 / (m + 4) := by
      rw [lt_div_iff₀ (by positivity), hm']
      nlinarith
    have hl := Real.log_lt_log hp (show (2 : ℝ)^k < 1 + (m : ℝ)^2 / (m + 4) by linarith)
    rw [Real.log_pow] at hl
    have hne : m ≠ 0 := hm.symm ▸ (by positivity : 2^k + 4 ≠ 0)
    rw [endpointRate, ite_eq_right hne]
    linarith

theorem endpoint_books {m k : ℕ} {r δ : ℝ} (hr : r < endpointRate m k) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
      ∀ {M α : Type} [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
        [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (a : M → α),
        Real.log (Fintype.card α : ℝ) / n ≤ r →
        ∃ L : Parity.UnitLink α n, ((Fano.uniform M).prod (bankNoiseLaw m n)).real
          (endpointMiss (endpointGain k : ℝ) L.rx (L.tx.send ∘ a) a) ≤ δ := by
  by_cases hm : m = 0
  · obtain ⟨N, hN⟩ := unit_books (g := (endpointGain k : ℝ))
      (by simpa only [endpointRate, hm, ite_true] using hr) hδ
    refine ⟨N, ?_⟩
    intro n hn hNn M α _ _ _ _ _ _ _ _ a ha
    obtain ⟨L, hL⟩ := hN n hn hNn a ha
    refine ⟨L, ?_⟩
    have hmp : MeasurePreserving
        (fun w : M × BankNoise m n => (w.1, w.2.2))
        ((Fano.uniform M).prod (bankNoiseLaw m n))
        ((Fano.uniform M).prod (stdGaussian (Space n))) :=
      (MeasurePreserving.id _).prod measurePreserving_snd
    have hset : endpointMiss (m := m) (endpointGain k : ℝ) L.rx (L.tx.send ∘ a) a =
        (fun w : M × BankNoise m n => (w.1, w.2.2)) ⁻¹'
          Parity.AnalogBooks.miss L.rx (fun x => (endpointGain k : ℝ) • L.tx.send (a x)) a := by
      ext w
      simp only [endpointMiss, endpointReceive, hm, ite_true, Set.mem_ofPred_eq,
        Set.mem_preimage, Parity.AnalogBooks.miss, Function.comp_apply]
    rw [hset, hmp.measureReal_preimage
      (Parity.AnalogBooks.measurable_miss _ _ _).nullMeasurableSet]
    exact hL
  · obtain ⟨N, hN⟩ := bank_books (m := m)
      (by simpa only [endpointRate, hm, ite_false] using hr) hδ
    refine ⟨N, ?_⟩
    intro n hn hNn M α _ _ _ _ _ _ _ _ a ha
    obtain ⟨L, hL⟩ := hN n hn hNn a ha
    exact ⟨L, by
      simpa only [endpointMiss, endpointReceive, hm, ite_false, bankMiss] using hL⟩

end Networks.Gap.AugLower
