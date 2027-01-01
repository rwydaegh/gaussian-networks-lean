import Networks.LocalBooks
import Networks.GapModel

/-!
# Achievability for the six-relay network

A packet consists of a uniformly distributed tuple of independent binary
words. Each relay uses a decoder at one earlier block. In particular H
stores the word it receives from P until U can send the same word.
-/

noncomputable section

namespace Networks.Gap

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace

abbrev Packet {ι : Type} (a : ι → ℕ) := (i : ι) → PayloadBits (a i)

private theorem packetRate {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (a : ι → ℕ) :
    Real.log (Fintype.card (Packet a) : ℝ) / n = ∑ i, payloadRate n (a i) := by
  rw [← payloadRate_sum]
  apply payloadRate_log_card
  rw [Fintype.card_pi]
  simp_rw [card_payloadBits]
  exact Finset.prod_pow_eq_pow_sum _ _ _

private theorem packet_core {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {a : ι → ℕ} (C : ScalarIC ι)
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

/-- The receiver extracts one time slot from the full word. -/
private def take {l n : ℕ} (e : Fin l ↪ Fin n) : Space n →ₗ[ℝ] Space l where
  toFun x := WithLp.toLp 2 (fun t => x (e t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A transmitter uses zero outside its own time slot. -/
private def put {l n : ℕ} (e : Fin l ↪ Fin n) (x : Space l) : Space n :=
  WithLp.toLp 2 (Function.extend e (fun t => x t) 0)

private theorem put_on {l n : ℕ} (e : Fin l ↪ Fin n) (x : Space l) (t : Fin l) :
    put e x (e t) = x t :=
  e.injective.extend_apply _ _ _

private theorem put_off {l n : ℕ} (e : Fin l ↪ Fin n) (x : Space l) (t : Fin n)
    (h : t ∉ Set.range e) : put e x t = 0 :=
  Function.extend_apply' _ _ _ h

private theorem sum_put {l n : ℕ} (e : Fin l ↪ Fin n) (f : Fin n → ℝ)
    (hf : ∀ t, t ∉ Set.range e → f t = 0) : ∑ t, f t = ∑ t, f (e t) := by
  rw [← Finset.sum_map]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro t _ ht
  apply hf
  simpa only [Set.mem_range, Finset.mem_map, Finset.mem_univ, true_and] using ht

private theorem put_norm_sq {l n : ℕ} (e : Fin l ↪ Fin n) (x : Space l) :
    ‖put e x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [Space, EuclideanSpace.real_norm_sq_eq]
  rw [sum_put e _ (fun t ht => by rw [put_off e x t ht, zero_pow (by decide : 2 ≠ 0)])]
  simp only [put_on]

private theorem take_gaussian {l n : ℕ} (e : Fin l ↪ Fin n) :
    MeasurePreserving (take e) (stdGaussian (Space n)) (stdGaussian (Space l)) := by
  have hm := (take e).continuous_of_finiteDimensional.measurable
  have hadj (x : Space n) (y : Space l) : ⟪take e x, y⟫ = ⟪x, put e y⟫ := by
    simp only [Space, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [sum_put e _ (fun t ht => by rw [put_off e y t ht, zero_mul])]
    simp only [put_on]
    rfl
  refine ⟨hm, Measure.ext_of_charFun ?_⟩
  funext y
  have he : charFun ((stdGaussian (Space n)).map (take e)) y =
      charFun (stdGaussian (Space n)) (put e y) := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [hadj]
  rw [he, charFun_stdGaussian, charFun_stdGaussian,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (put_norm_sq e y)]

private def slotIndex {k l n : ℕ} (h : k*l ≤ n) (i : Fin k) : Fin l ↪ Fin n where
  toFun t := Fin.castLE h (finProdFinEquiv (i,t))
  inj' := by
    intro x y he
    exact (Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective h he))).2

private theorem take_put {k l n : ℕ} (h : k*l ≤ n) (i j : Fin k) (x : Space l) :
    take (slotIndex h i) (put (slotIndex h j) x) = if i = j then x else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    ext t
    exact put_on _ _ _
  · simp only [hij, ite_false]
    ext t
    apply put_off
    rintro ⟨u, hu⟩
    apply hij
    change Fin.castLE h (finProdFinEquiv (j,u)) = Fin.castLE h (finProdFinEquiv (i,t)) at hu
    exact ((Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective h hu))).1).symm

private theorem sink_book {ι : Type} [Fintype ι] [DecidableEq ι] {l n : ℕ} {a : ι → ℕ}
    (h : Fintype.card ι * l ≤ n) {g δ : ℝ}
    (B : (i : ι) → Parity.UnitLink (PayloadBits (a i)) l)
    (hsmall : ∀ i, ((Fano.uniform (Packet a)).prod (stdGaussian (Space l))).real
      (Parity.AnalogBooks.miss (B i).rx (fun x => g • (B i).tx.send (x i)) (fun x => x i)) ≤ δ) :
    ∃ (tx : (i : ι) → Parity.Tx (PayloadBits (a i)) n)
      (rx : Parity.Rx (Packet a) n),
      ((Fano.uniform (Packet a)).prod (stdGaussian (Space n))).real
        (Parity.AnalogBooks.miss rx (fun x => ∑ i, g • (tx i).send (x i)) id) ≤
          (Fintype.card ι : ℝ) * δ := by
  let slot (i : ι) := slotIndex h (Fintype.equivFin ι i)
  have hl (i : ι) : (l : ℝ) ≤ n := by
    have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast (Nat.le_mul_of_pos_left l hc).trans h
  let tx (i : ι) : Parity.Tx (PayloadBits (a i)) n :=
    ⟨fun x => put (slot i) ((B i).tx.send x),
      fun x => (put_norm_sq _ _).le.trans (((B i).tx.peak x).trans (hl i))⟩
  let rx : Parity.Rx (Packet a) n :=
    ⟨fun y i => (B i).rx.read (take (slot i) y),
      Measurable.of_eval (fun i => (B i).rx.meas.comp
        (take (slot i)).continuous_of_finiteDimensional.measurable)⟩
  let miss (i : ι) :=
    Parity.AnalogBooks.miss (B i).rx (fun (x : Packet a) => g • (B i).tx.send (x i)) (fun x => x i)
  let extract (i : ι) := fun w : Packet a × Space n => (w.1, take (slot i) w.2)
  have he (i : ι) : MeasurePreserving (extract i)
      ((Fano.uniform (Packet a)).prod (stdGaussian (Space n)))
      ((Fano.uniform (Packet a)).prod (stdGaussian (Space l))) :=
    (MeasurePreserving.id _).prod (take_gaussian (slot i))
  refine ⟨tx, rx, (measureReal_mono (s₂ := ⋃ i, extract i ⁻¹' miss i) ?_).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)⟩
  · intro w hw
    by_contra hb
    apply hw
    funext i
    have hex : extract i w ∉ miss i := fun hi => hb (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hsignal :
        take (slot i) (∑ j, g • (tx j).send (w.1 j)) = g • (B i).tx.send (w.1 i) := by
      rw [map_sum]
      simp only [tx, slot, map_smul, take_put, Equiv.apply_eq_iff_eq, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change (B i).rx.read (take (slot i) ((∑ j, g • (tx j).send (w.1 j)) + w.2)) = w.1 i
    rw [map_add, hsignal]
    exact not_ne_iff.mp hex
  · calc
      _ ≤ ∑ _ : ι, δ := by
        apply Finset.sum_le_sum
        intro i _
        rw [(he i).measureReal_preimage
          (Parity.AnalogBooks.measurable_miss _ _ _).nullMeasurableSet]
        exact hsmall i
      _ = (Fintype.card ι : ℝ) * δ := by simp [nsmul_eq_mul]

private theorem unit_books {r g δ : ℝ} (hr : r < Real.log (1 + g^2) / 2) (hδ : 0 < δ) :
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
private theorem receiver_rate {k : ℕ} (hk : 0 < k) {d q : ℝ} (hd : 0 ≤ d)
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

section LocalCodes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {a : ι → ℕ}
local notation "V" => Node ι
local notation "Msg" => Packet a
local notation "W" => Space n

/-- Transmit blocks are numbered relative to a packet's source block. -/
def offset : V → Fin 6
  | .R _ => 1
  | .P _ => 2
  | .E _ => 3
  | .H _ | .U _ => 4
  | .D _ => 5

private structure Books (a : ι → ℕ) (n : ℕ) where
  src : Parity.UnitLink (Packet a) n
  gate : (i : ι) → Parity.UnitLink (PayloadBits (a i)) n
  enc : (i : ι) → Parity.Tx (PayloadBits (a i)) n
  dec : (i : ι) → Parity.Rx (PayloadBits (a i)) n
  destTx : (i : ι) → Parity.Tx (PayloadBits (a i)) n
  destRx : Parity.Rx (Packet a) n

private def Books.ideal (B : Books a n) (v : V) (x : Msg) : W :=
  match v with
  | .R i | .P i | .H i | .U i => (B.gate i).tx.send (x i)
  | .E i => (B.enc i).send (x i)
  | .D i => (B.destTx i).send (x i)

private def Books.relay (B : Books a n) (v : V) (y : Fin 6 → W) : W :=
  match v with
  | .R i => (B.gate i).tx.send (B.src.rx.read (y 0) i)
  | .P i => (B.gate i).tx.send ((B.gate i).rx.read (y 1))
  | .E i => (B.enc i).send ((B.gate i).rx.read (y 2))
  | .H i => (B.gate i).tx.send ((B.gate i).rx.read (y 2))
  | .U i => (B.gate i).tx.send ((B.dec i).read (y 3))
  | .D i => (B.destTx i).send ((B.gate i).rx.read (y 4))

private theorem measurable_read {α β : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) (g : Parity.Rx α n) (i : Fin 6) :
    Measurable (fun y : Fin 6 → W => f (g.read (y i))) :=
  (measurable_of_finite f).comp (g.meas.comp (measurable_pi_apply i))

private def Books.pipeline (B : Books a n) : Parity.Pipeline V Msg n where
  delay := offset
  source := B.src.tx.send
  peak_source := B.src.tx.peak
  relay := B.relay
  measurable_relay := by
    intro v
    cases v with
    | R i => exact measurable_read (fun x : Msg => (B.gate i).tx.send (x i)) B.src.rx 0
    | P i => exact measurable_read (B.gate i).tx.send (B.gate i).rx 1
    | E i => exact measurable_read (B.enc i).send (B.gate i).rx 2
    | H i => exact measurable_read (B.gate i).tx.send (B.gate i).rx 2
    | U i => exact measurable_read (B.gate i).tx.send (B.dec i) 3
    | D i => exact measurable_read (B.destTx i).send (B.gate i).rx 4
  peak_relay := by intro v y; cases v <;> simp only [Books.relay] <;> apply Parity.Tx.peak
  past := by
    intro v x y h
    cases v <;> simp only [Books.relay, offset] at *
    all_goals simp (disch := decide) only [h]
  decode := B.destRx.read
  measurable_decode := B.destRx.meas

open Parity.AnalogBooks (miss measurable_miss)

variable (C : ScalarIC (ι)) (h : ι → ℚ) (B : Books a n)

private def Books.event : Option V → Set (Msg × W)
  | some (.R _) => miss B.src.rx (fun x => (endpointGain (Fintype.card ι) : ℝ) • B.src.tx.send x) id
  | some (.P i) | some (.E i) | some (.H i) | some (.D i) =>
    miss (B.gate i).rx (fun x => (h i : ℝ) • (B.gate i).tx.send (x i)) (fun x => x i)
  | some (.U i) =>
    miss (B.dec i) (fun x => C.signal (fun j => (B.enc j).send (x j)) i) (fun x => x i)
  | none => miss B.destRx (fun x => ∑ i, (endpointGain (Fintype.card ι) : ℝ) • (B.destTx i).send (x i)) id

private theorem Books.measurable_event (v : Option V) : MeasurableSet (B.event C h v) := by
  rcases v with _ | v
  · simp only [Books.event]
    apply measurable_miss
  cases v <;> simp only [Books.event] <;> apply measurable_miss

private theorem Books.correct (v : V) (x : Msg) (src : Fin 6 → W)
    (tx : Fin 6 → V → W) (z : Fin 6 → W)
    (hs : src 0 = B.src.tx.send x)
    (ht : ∀ j, level j < level v → tx (offset j) j = B.ideal j x)
    (hok : ∀ t, (x, z t) ∉ B.event C h (some v)) :
    B.relay v (fun t => (sourceGain (endpointGain (Fintype.card ι)) v : ℝ) • src t +
      mix (tx t) ((channel C h).gain v) + z t) = B.ideal v x := by
  have he (j : V) (s : Fin 6) (hd : offset j = s) (hl : level j < level v) :
      tx s j = B.ideal j x := hd ▸ ht j hl
  cases v with
  | R i =>
    have hw : B.src.rx.read ((endpointGain (Fintype.card ι) : ℝ) • B.src.tx.send x + z 0) = x :=
      not_ne_iff.mp (hok 0)
    simp only [Books.relay, Books.ideal, sourceGain, mix_R, add_zero, hs, hw]
  | P i =>
    simp only [Books.relay, Books.ideal, sourceGain, mix_P, Rat.cast_zero, zero_smul, zero_add,
      he (.R i) 1 rfl (by simp [level]), Books.ideal]
    exact congrArg (B.gate i).tx.send (not_ne_iff.mp (hok 1))
  | E i =>
    simp only [Books.relay, Books.ideal, sourceGain, mix_E, Rat.cast_zero, zero_smul, zero_add,
      he (.P i) 2 rfl (by simp [level]), Books.ideal]
    exact congrArg (B.enc i).send (not_ne_iff.mp (hok 2))
  | H i =>
    simp only [Books.relay, Books.ideal, sourceGain, mix_H, Rat.cast_zero, zero_smul, zero_add,
      he (.P i) 2 rfl (by simp [level]), Books.ideal]
    exact congrArg (B.gate i).tx.send (not_ne_iff.mp (hok 2))
  | U i =>
    have hE (j : ι) : tx 3 (.E j) = (B.enc j).send (x j) := he (.E j) 3 rfl (by simp [level])
    simp only [Books.relay, Books.ideal, sourceGain, mix_U, Rat.cast_zero, zero_smul, zero_add, hE]
    exact congrArg (B.gate i).tx.send (not_ne_iff.mp (hok 3))
  | D i =>
    have hc (y : W) : ((h i / 2 : ℚ) : ℝ) • (y + y) = (h i : ℝ) • y := by
      push_cast
      module
    simp only [Books.relay, Books.ideal, sourceGain, mix_D, Rat.cast_zero, zero_smul, zero_add,
      he (.H i) 4 rfl (by simp [level]), he (.U i) 4 rfl (by simp [level]), Books.ideal, hc]
    exact congrArg (B.destTx i).send (not_ne_iff.mp (hok 4))

private def Books.local (δ : ℝ)
    (hsmall : ∀ v, ((Fano.uniform Msg).prod (stdGaussian W)).real (B.event C h v) ≤ δ) :
    B.pipeline.Local (channel C h) δ where
  ideal := B.ideal
  bad := fun v _ => B.event C h v
  measurable := fun v _ => B.measurable_event C h v
  small := fun v _ => hsmall v
  local_relay := by
    intro v x src tx z hs _ ht _ _ hok
    simpa only [channel, Books.pipeline, mix] using
      (B.correct C h v x src tx z hs ht hok)
  local_sink := by
    intro x tx z ht hok
    change B.destRx.read (mix tx ((channel C h).sink) + z) = x
    rw [mix_sink]
    have hd (i : ι) : tx (.D i) = (B.destTx i).send (x i) := ht (.D i) rfl
    simp only [hd]
    exact not_ne_iff.mp hok

end LocalCodes

/-- Restrict a reliable product code to the integer packet sizes. Choosing
one restriction for all receivers preserves the joint error bound. -/
private theorem exact_packet_core {ι : Type} [Fintype ι] [DecidableEq ι]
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

/-- The gate sum is achievable with wordwise power ceilings whenever
the unit-power interference core achieves the strictly larger target vector.
All rates in the statement are in nats per channel use. -/
theorem lower {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ScalarIC ι) (h : ι → ℚ) (c : ι → ℝ)
    (hh : ∀ i, 0 < h i ∧ h i < 1)
    (hm : ∀ i, Real.log (1 + (h i : ℝ)^2) / 2 < c i)
    (hreg : c ∈ C.region) (hUnit : ∀ i, C.power i = 1) :
    (channel C h).achievable (∑ i, Real.log (1 + (h i : ℝ)^2) / 2) := by
  let k := Fintype.card ι
  by_cases hk : k = 0
  · let : IsEmpty ι := Fintype.card_eq_zero_iff.mp hk
    simpa using (channel C h).zero_achievable
  have hk' : 0 < k := Nat.pos_of_ne_zero hk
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
  change (channel C h).achievable S
  refine ⟨Finset.sum_nonneg fun i _ => (hdpos i).le, ?_⟩
  intro ε hε N
  obtain ⟨b, hb⟩ := exists_nat_gt (10 * S / ε)
  have hpipe (r : ℝ) (hr : S - ε / 2 ≤ r) :
      S - ε ≤ (b : ℝ) / ((b : ℝ) + 5) * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hε, (div_lt_iff₀ hε).mp hb,
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  let count := (Fintype.card (Fin b × Option (Node ι) × Fin 6) : ℝ)
  let δ := ε / (count + 1)
  let e := δ / ((k : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have heD : e ≤ δ := by
    dsimp [e]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have heK : (k : ℝ) * e ≤ δ := by
    dsimp [e]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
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
  obtain ⟨q, hq₀, hq₁⟩ := exists_between (endpoint_rate_margin k)
  obtain ⟨N₀, hN₀⟩ := unit_books hq₁ he
  choose N₁ hN₁ using fun i => unit_books (g := (h i : ℝ)) (r := r i) (hrd i) he
  obtain ⟨N₂, hN₂⟩ := receiver_rate hk' (show 0 ≤ d₀ from div_nonneg hlog.le (by norm_num))
    (show (k : ℝ) * d₀ < q from hq₀) N₀
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((k : ℝ) * Real.log 2 / (ε / 4))
  obtain ⟨n, hn, hN, v, hv, hcard, herr⟩ := exact_packet_core C hreg hr0 hrc he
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
  obtain ⟨tx, rx, hdest⟩ := sink_book (a := a) hslots Z hZ
  let B : Books a n := ⟨src, G, enc, dec, tx, rx⟩
  have hsmall (j : Option (Node ι)) :
      ((Fano.uniform (Packet a)).prod (stdGaussian (Space n))).real (B.event C h j) ≤ δ := by
    rcases j with _ | j
    · exact hdest.trans heK
    cases j with
    | R i => exact hsrc.trans heD
    | P i | E i | H i | D i => exact (hG i).trans heD
    | U i => exact (hcore i).trans (herr.trans heD)
  let L := B.local C h δ hsmall
  refine ⟨(b+5)*n, by positivity, le_trans (show N ≤ n by omega)
    (Nat.le_mul_of_pos_left _ (by omega)), B.pipeline.code b, B.pipeline.code_peak b, ?_,
    (L.error_le b).trans ?_⟩
  · rw [B.pipeline.code_rate]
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

#print axioms Networks.Gap.lower
