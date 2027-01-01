import Networks.GapAugLowerCode

/-! Blockwise decoding on the complement of the local test events. -/

noncomputable section

namespace Networks.Gap.AugLower

open Letters Letters.Channel MeasureTheory
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p l n b : ℕ} {a : ι → ℕ}
local notation "V" => AugNode m p ι
local notation "Msg" => Packet a

variable (B : Books a l n) (hs : Fintype.card ι * l ≤ n) (focus : ι)
  (C : ScalarIC ι) (h : ι → ℚ)

local notation "Q" => B.pipeline (m := m) (p := p) hs focus
local notation "Qcode" => Pipeline.code Q b (B.measurable_decode hs)
local notation "H" => augChannel C h focus m p
local notation "g" => (endpointGain (Fintype.card ι) : ℝ)

set_option maxHeartbeats 1000000 in
/-- As long as the ideal receiver tests all succeed for one packet, the
actual network decodes it. Only the scheduled earlier observations are
used in each step, so tests for other packets are unnecessary here. -/
theorem Books.success (j : Fin b) (w : (Qcode).Sample)
    (hok : ∀ v, (Q).test (B.measurable_decode hs) j w ∉ B.bad (m := m) (p := p) hs focus C h v) :
    (Q).decode (splitBlock (block j (Q).sinkAt) ((H).received Qcode w)) = w.1.1 j := by
  let x : Msg := w.1.1 j
  let z := ((Q).test (B.measurable_decode hs) j w).2
  let tx (t : Fin 8) (v : V) : Space n :=
    splitBlock (block j t) ((H).transmit Qcode v w.1)
  let codeword (i : ι) := (B.gate i).tx.send (x i)
  let destword (i : ι) := (B.dest i).tx.send (x i)
  have ht (v : V) : tx (delay v) v = B.relay hs focus v
      (splitBlock (block j (readAt focus v)) ((H).observed Qcode v w.1)) :=
    (Q).transmit_block H _ j v w.1
  have hsend : splitBlock (block j 0) ((Qcode).send w.1.1) = B.src.tx.send x :=
    (Q).send_block _ j w.1.1
  have hFirst (q : Fin m) : tx 1 (.first q) = bankForward (B.src.tx.send x + z.1 (.first q)) := by
    rw [show tx 1 (.first q) = _ from ht (.first q), aug_observed_first, map_add]
    simp only [readAt, hsend]
    rfl
  have hR (i : ι) : tx 2 (.main (.R i)) = codeword i := by
    have hgood : B.src.rx.read (endpointReceive g (B.src.tx.send x) (inNoise i z)) = x :=
      not_ne_iff.mp (hok (.inl (.main (.R i))))
    have he : splitBlock (block j (readAt (m := m) (p := p) focus (.main (.R i))))
        ((H).observed Qcode (.main (.R i)) w.1) = endpointReceive g (B.src.tx.send x) (inNoise i z) := by
      have hz : splitBlock (block j (readAt (m := m) (p := p) focus (.main (.R i))))
          (w.1.2 (.main (.R i))) = z.1 (.main (.R i)) := rfl
      rw [aug_observed_R, map_add, hz]
      by_cases hm : m = 0
      ·
        simp only [endpointReceive, readAt, hm, ite_true, map_smul, hsend, inNoise]
      · simp only [endpointReceive, readAt, hm, ite_false, map_sum, bankReceive]
        change (∑ q : Fin m, tx 1 (.first q)) + z.1 (.main (.R i)) = _
        simp only [hFirst, inNoise]
    rw [show tx 2 (.main (.R i)) = _ from ht (.main (.R i)), he]
    exact congrArg (fun x : Msg => (B.gate i).tx.send (x i)) hgood
  have hGate (i : ι) (v : V) (hv : (x, z.1 v) ∉ B.gateMiss h i) :
      (B.gate i).rx.read ((h i : ℝ) • codeword i + z.1 v) = x i :=
    not_ne_iff.mp hv
  have hP (i : ι) : tx 3 (.main (.P i)) = codeword i := by
    rw [show tx 3 (.main (.P i)) = _ from ht (.main (.P i)), aug_observed_P, map_add, map_smul]
    change (B.gate i).tx.send ((B.gate i).rx.read ((h i : ℝ) • tx 2 (.main (.R i)) +
      z.1 (.main (.P i)))) = _
    rw [hR, hGate i (.main (.P i)) (hok (.inl (.main (.P i))))]
  have hE (i : ι) : tx 4 (.main (.E i)) = (B.enc i).send (x i) := by
    rw [show tx 4 (.main (.E i)) = _ from ht (.main (.E i)), aug_observed_E, map_add, map_smul]
    change (B.enc i).send ((B.gate i).rx.read ((h i : ℝ) • tx 3 (.main (.P i)) +
      z.1 (.main (.E i)))) = _
    rw [hP, hGate i (.main (.E i)) (hok (.inl (.main (.E i))))]
  have hpad (q : Fin p) : tx 4 (.pad q) = if q.val = 0 then codeword focus else 0 := by
    rw [show tx 4 (.pad q) = _ from ht (.pad q), aug_observed_pad, map_add, map_smul]
    change (B.relay hs focus (.pad q)) ((h focus : ℝ) • tx 3 (.main (.P focus)) +
      z.1 (.pad q)) = _
    simp only [Books.relay, hP]
    split
    · exact congrArg (B.gate focus).tx.send (hGate focus (.pad q) (hok (.inl (.pad q))))
    · rfl
  have hH (i : ι) : tx 5 (.main (.H i)) = codeword i := by
    have hgood := hGate i (.main (.H i)) (hok (.inl (.main (.H i))))
    have hz : splitBlock (block j (readAt (m := m) (p := p) focus (.main (.H i))))
        (w.1.2 (.main (.H i))) = z.1 (.main (.H i)) := rfl
    rw [show tx 5 (.main (.H i)) = _ from ht (.main (.H i)), aug_observed_H, map_add, hz]
    by_cases hi : p ≠ 0 ∧ i = focus
    · rw [ite_eq_left hi, show readAt (m := m) (p := p) focus (.main (.H i)) = 4 from ite_eq_left hi]
      simp only [map_sum, map_smul, Books.relay, Function.comp_apply]
      change (B.gate i).tx.send ((B.gate i).rx.read ((∑ q : Fin p, (h i : ℝ) • tx 4 (.pad q)) +
        z.1 (.main (.H i)))) = _
      let q₀ : Fin p := ⟨0, Nat.pos_of_ne_zero hi.1⟩
      have hsum : (∑ q : Fin p, (h i : ℝ) • tx 4 (.pad q)) = (h i : ℝ) • codeword i := by
        rw [Finset.sum_eq_single q₀]
        · rw [hpad, ite_eq_left rfl, hi.2]
        · intro q _ hq
          rw [hpad, ite_eq_right (fun hv => hq (Fin.ext hv)), smul_zero]
        · simp
      rw [hsum, hgood]
    · rw [ite_eq_right hi, show readAt (m := m) (p := p) focus (.main (.H i)) = 3 from ite_eq_right hi]
      simp only [map_smul, Books.relay, Function.comp_apply]
      change (B.gate i).tx.send ((B.gate i).rx.read ((h i : ℝ) • tx 3 (.main (.P i)) +
        z.1 (.main (.H i)))) = _
      rw [hP, hgood]
  have hU (i : ι) : tx 5 (.main (.U i)) = codeword i := by
    have hgood : (B.dec i).read (C.signal (fun q => (B.enc q).send (x q)) i +
      z.1 (.main (.U i))) = x i := not_ne_iff.mp (hok (.inl (.main (.U i))))
    rw [show tx 5 (.main (.U i)) = _ from ht (.main (.U i)), aug_observed_U]
    simp only [readAt, ScalarIC.signal, map_add, map_sum, map_smul, Books.relay, Function.comp_apply]
    change (B.gate i).tx.send ((B.dec i).read ((∑ q, (C.gain i q : ℝ) • tx 4 (.main (.E q))) +
      z.1 (.main (.U i)))) = _
    simpa only [hE, ScalarIC.signal] using congrArg (B.gate i).tx.send hgood
  have hD (i : ι) : tx 6 (.main (.D i)) = put (slot hs i) (destword i) := by
    rw [show tx 6 (.main (.D i)) = _ from ht (.main (.D i)), aug_observed_D, map_add, map_smul, map_add]
    change put (slot hs i) ((B.dest i).tx.send ((B.gate i).rx.read
      ((↑(h i / 2) : ℝ) • (tx 5 (.main (.H i)) + tx 5 (.main (.U i))) +
        z.1 (.main (.D i))))) = _
    rw [hH, hU]
    have he : ((h i / 2 : ℚ) : ℝ) • (codeword i + codeword i) = (h i : ℝ) • codeword i := by
      push_cast
      module
    rw [he, hGate i (.main (.D i)) (hok (.inl (.main (.D i))))]
  have hlast (q : Fin m) (i : ι) : take (slot hs i) (tx 7 (.last q)) =
      bankForward (destword i + take (slot hs i) (z.1 (.last q))) := by
    rw [show tx 7 (.last q) = _ from ht (.last q), aug_observed_last, map_add, map_sum]
    change take (slot hs i) (slotMap hs bankForward
      ((∑ i, tx 6 (.main (.D i))) + z.1 (.last q))) = _
    have he : take (slot hs i) (∑ i, tx 6 (.main (.D i))) = destword i := by
      simpa only [hD, one_smul, slot] using take_sum_put hs 1 destword i
    rw [slot, take_slotMap, map_add, ← slot, he]
  funext i
  have hgood : (B.dest i).rx.read (endpointReceive g (destword i) (outNoise hs i z)) = x i :=
    not_ne_iff.mp (hok (.inr i))
  refine (congrArg (B.dest i).rx.read ?_).trans hgood
  change take (slot hs i) (splitBlock (block j (sinkAt m)) ((H).received Qcode w)) = _
  have hz : splitBlock (block j (sinkAt m)) w.2 = z.2 := rfl
  rw [aug_received_eq, map_add, hz, map_add]
  by_cases hm : m = 0
  · simp only [sinkAt, endpointReceive, hm, ite_true, map_sum, map_smul]
    change (∑ q, g • take (slot hs i) (tx 6 (.main (.D q)))) + take (slot hs i) z.2 = _
    have hsum : take (slot hs i) (∑ q, g • tx 6 (.main (.D q))) = g • destword i := by
      simpa only [hD, slot] using take_sum_put hs g destword i
    simp only [map_sum, map_smul] at hsum
    rw [hsum]
    rfl
  · simp only [sinkAt, endpointReceive, hm, ite_false, map_sum, bankReceive]
    change (∑ q : Fin m, take (slot hs i) (tx 7 (.last q))) + take (slot hs i) z.2 = _
    simp only [hlast, outNoise]

end Networks.Gap.AugLower
