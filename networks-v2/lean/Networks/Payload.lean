import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
The bit-level code and integer rate allocation for the parity relay.
Bit strings are vectors over the two-element ring. Rates are in nats per use.
These results describe the ideal trajectory where all underlying channel
decoders returned their transmitted digital indices.
-/

namespace Networks

open Finset
open scoped BigOperators

/-- A fixed-length binary word, with addition given by bitwise XOR. -/
abbrev PayloadBits (length : ℕ) := Fin length → ZMod 2

/-- The common digital index is the XOR of all extra words in one column. -/
def parityWord {m len : ℕ} (extras : Fin m → PayloadBits len) : PayloadBits len :=
  fun i => ∑ a, extras a i

/-- A row decoder sees just the parity and the extra words of the other rows. -/
def recoverParityWord {m len : ℕ} (row : Fin m) (parity : PayloadBits len)
    (others : {b : Fin m // b ≠ row} → PayloadBits len) : PayloadBits len :=
  fun i => parity i + ∑ b, others b i

theorem recoverParityWord_parityWord {m len : ℕ} (extras : Fin m → PayloadBits len)
    (row : Fin m) :
    recoverParityWord row (parityWord extras) (fun b => extras b.val) = extras row := by
  funext i
  have hcancel : ∀ x : ZMod 2, x + x = 0 := by decide
  change (∑ b, extras b i) + (∑ b : {b : Fin m // b ≠ row}, extras b.val i) = extras row i
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun b => extras b i) row,
    add_assoc, hcancel, add_zero]

/-- The four independent subindices in a cell. Both gate messages and both
destination messages have length `total` if `core ≤ total`. -/
abbrev PayloadCell (total core : ℕ) :=
  PayloadBits core × PayloadBits (total - core) ×
    PayloadBits (total - core) × PayloadBits core

namespace PayloadCell

variable {total core : ℕ}

/-- The first gate carries the core word and part of the bypass. -/
def gateA (x : PayloadCell total core) :
    PayloadBits core × PayloadBits (total - core) := (x.1, x.2.2.1)

/-- The second gate carries the extra word and the rest of the bypass. -/
def gateB (x : PayloadCell total core) :
    PayloadBits (total - core) × PayloadBits core := (x.2.1, x.2.2.2)

/-- The index for the coherent channel, as formed at H. -/
def coherent (a : PayloadBits core × PayloadBits (total - core))
    (b : PayloadBits (total - core) × PayloadBits core) :
    PayloadBits core × PayloadBits (total - core) := (a.1, b.1)

/-- The index for the bypass channel, as formed at L. -/
def bypass (a : PayloadBits core × PayloadBits (total - core))
    (b : PayloadBits (total - core) × PayloadBits core) :
    PayloadBits (total - core) × PayloadBits core := (a.2, b.2)

/-- The destination restores the four cell subindices. -/
def decode (d : PayloadBits core × PayloadBits (total - core))
    (f : PayloadBits (total - core) × PayloadBits core) : PayloadCell total core :=
  (d.1, d.2, f.1, f.2)

@[simp] theorem decode_coherent_bypass (x : PayloadCell total core) :
    decode (coherent (gateA x) (gateB x)) (bypass (gateA x) (gateB x)) = x := rfl

/-- The index formed at U from its decoded core word, parity, and the
other rows' B gates agrees with the index formed at H. -/
theorem coherent_recovery {m : ℕ} (x : Fin m → PayloadCell total core) (a : Fin m) :
    ((gateA (x a)).1, recoverParityWord a (parityWord (fun b => (gateB (x b)).1))
      (fun b => (gateB (x b.val)).1)) = coherent (gateA (x a)) (gateB (x a)) := by
  rw [recoverParityWord_parityWord]
  rfl

end PayloadCell

/-- The product message alphabet across all rows and columns. -/
abbrev PayloadGrid (m k total : ℕ) (core : Fin k → ℕ) :=
  (a : Fin m) → (i : Fin k) → PayloadCell total (core i)

/-- The full parity link carries one extra word for each column. -/
abbrev PayloadParity (k total : ℕ) (core : Fin k → ℕ) :=
  (i : Fin k) → PayloadBits (total - core i)

/-- Independent fresh payload for Z is the last factor. -/
abbrev PayloadMessage (m k total : ℕ) (core : Fin k → ℕ) (fresh : ℕ) :=
  PayloadGrid m k total core × PayloadBits fresh

/-- The transmitter at J sends one parity index for each column. -/
def payloadGridParity {m k total : ℕ} {core : Fin k → ℕ}
    (x : PayloadGrid m k total core) : PayloadParity k total core :=
  fun i => parityWord (fun a => (PayloadCell.gateB (x a i)).1)

/-- U takes its decoded core index, J, and only the B indices from the other
rows of its own column. -/
def payloadCoherentU {m k total : ℕ} {core : Fin k → ℕ} (a : Fin m) (i : Fin k)
    (v : PayloadBits (core i)) (j : PayloadParity k total core)
    (others : {b : Fin m // b ≠ a} →
      PayloadBits (total - core i) × PayloadBits (core i)) :
    PayloadBits (core i) × PayloadBits (total - core i) :=
  (v, recoverParityWord a (j i) (fun b => (others b).1))

/-- The complete digital decoder uses the coherent, bypass, and fresh
indices at the destination. -/
def decodePayloadMessage {m k total fresh : ℕ} {core : Fin k → ℕ}
    (d : (a : Fin m) → (i : Fin k) → PayloadBits (core i) × PayloadBits (total - core i))
    (f : (a : Fin m) → (i : Fin k) → PayloadBits (total - core i) × PayloadBits (core i))
    (z : PayloadBits fresh) : PayloadMessage m k total core fresh :=
  ((fun a i => PayloadCell.decode (d a i) (f a i)), z)

/-- On the ideal digital trajectory the sink recovers the source message.
The coherent index sent from U can be used because it equals H's index. -/
theorem decodePayloadMessage_ideal {m k total fresh : ℕ} {core : Fin k → ℕ}
    (x : PayloadMessage m k total core fresh) :
    decodePayloadMessage
      (fun a i => payloadCoherentU a i (PayloadCell.gateA (x.1 a i)).1
        (payloadGridParity x.1) (fun b => PayloadCell.gateB (x.1 b.val i)))
      (fun a i => PayloadCell.bypass (PayloadCell.gateA (x.1 a i))
        (PayloadCell.gateB (x.1 a i))) x.2 = x := by
  apply Prod.ext
  · funext a i
    change PayloadCell.decode _ _ = x.1 a i
    dsimp only
    rw [show payloadCoherentU a i (PayloadCell.gateA (x.1 a i)).1
        (payloadGridParity x.1) (fun b => PayloadCell.gateB (x.1 b.val i)) =
        PayloadCell.coherent (PayloadCell.gateA (x.1 a i)) (PayloadCell.gateB (x.1 a i))
      from PayloadCell.coherent_recovery (fun b => x.1 b i) a]
    exact PayloadCell.decode_coherent_bypass (x.1 a i)
  · rfl

@[simp] theorem card_payloadBits (len : ℕ) : Fintype.card (PayloadBits len) = 2 ^ len := by
  simp [PayloadBits, ZMod.card]

theorem card_payloadPair (total core : ℕ) (h : core ≤ total) :
    Fintype.card (PayloadBits core × PayloadBits (total - core)) = 2 ^ total ∧
    Fintype.card (PayloadBits (total - core) × PayloadBits core) = 2 ^ total := by
  simp only [Fintype.card_prod, card_payloadBits, ← pow_add]
  rw [Nat.sub_add_cancel h, Nat.add_comm core _, Nat.sub_add_cancel h]
  exact ⟨rfl, rfl⟩

theorem card_payloadCell (total core : ℕ) (h : core ≤ total) :
    Fintype.card (PayloadCell total core) = 2 ^ (2 * total) := by
  simp only [PayloadCell, Fintype.card_prod, card_payloadBits, ← pow_add]
  congr 1
  omega

theorem card_payloadGrid (m k total : ℕ) (core : Fin k → ℕ)
    (h : ∀ i, core i ≤ total) :
    Fintype.card (PayloadGrid m k total core) = 2 ^ (2 * m * k * total) := by
  simp only [PayloadGrid, Fintype.card_pi]
  simp_rw [card_payloadCell total _ (h _)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
  congr 1
  ring

theorem card_payloadParity (k total : ℕ) (core : Fin k → ℕ) :
    Fintype.card (PayloadParity k total core) = 2 ^ (∑ i, (total - core i)) := by
  change Fintype.card ((i : Fin k) → PayloadBits (total - core i)) = _
  rw [Fintype.card_pi]
  simp_rw [card_payloadBits]
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem card_payloadMessage (m k total : ℕ) (core : Fin k → ℕ) (fresh : ℕ)
    (h : ∀ i, core i ≤ total) :
    Fintype.card (PayloadMessage m k total core fresh) =
      2 ^ (2 * m * k * total + fresh) := by
  simp only [PayloadMessage, Fintype.card_prod, card_payloadGrid m k total core h,
    card_payloadBits, pow_add]

/-- Actual rate in nats per use of a binary payload. -/
noncomputable def payloadRate (n len : ℕ) : ℝ := (len : ℝ) * Real.log 2 / (n : ℝ)

theorem payloadRate_log_card {n len card : ℕ} (h : card = 2 ^ len) :
    Real.log (card : ℝ) / (n : ℝ) = payloadRate n len := by
  simp [h, payloadRate, Real.log_pow]

theorem payloadRate_message (m k n total : ℕ) (core : Fin k → ℕ) (fresh : ℕ)
    (h : ∀ i, core i ≤ total) :
    Real.log (Fintype.card (PayloadMessage m k total core fresh) : ℝ) / (n : ℝ) =
      payloadRate n (2 * m * k * total + fresh) :=
  payloadRate_log_card (card_payloadMessage m k total core fresh h)

theorem payloadRate_add (n x y : ℕ) :
    payloadRate n (x + y) = payloadRate n x + payloadRate n y := by
  unfold payloadRate
  push_cast
  ring

theorem payloadRate_sub (n x y : ℕ) (h : x ≤ y) :
    payloadRate n (y - x) = payloadRate n y - payloadRate n x := by
  rw [eq_sub_iff_add_eq, ← payloadRate_add, Nat.sub_add_cancel h]

theorem payloadRate_sum {ι : Type*} (n : ℕ) (s : Finset ι) (x : ι → ℕ) :
    payloadRate n (∑ i ∈ s, x i) = ∑ i ∈ s, payloadRate n (x i) := by
  simp only [payloadRate, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]

/-- Convert a nonnegative target rate in nats to an integer bit length. -/
noncomputable def floorPayloadLength (n : ℕ) (r : ℝ) : ℕ :=
  ⌊(n : ℝ) * r / Real.log 2⌋₊

theorem floorPayloadLength_mono (n : ℕ) : Monotone (floorPayloadLength n) := by
  intro r s h
  apply Nat.floor_mono
  gcongr

theorem floorPayloadLength_bounds {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    r - Real.log 2 / (n : ℝ) < payloadRate n (floorPayloadLength n r) ∧
      payloadRate n (floorPayloadLength n r) ≤ r := by
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have nPos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hLo := Nat.lt_floor_add_one ((n : ℝ) * r / Real.log 2)
  have hHi := Nat.floor_le (show 0 ≤ (n : ℝ) * r / Real.log 2 by positivity)
  change (n : ℝ) * r / Real.log 2 < (floorPayloadLength n r : ℝ) + 1 at hLo
  change (floorPayloadLength n r : ℝ) ≤ (n : ℝ) * r / Real.log 2 at hHi
  have hLo' := (div_lt_iff₀ logPos).mp hLo
  have hHi' := (le_div_iff₀ logPos).mp hHi
  unfold payloadRate
  constructor
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ nPos]
    linarith
  · apply (div_le_iff₀ nPos).mpr
    simpa [mul_comm] using hHi'

/-- Flooring the total and the core lengths separately perturbs a column's
parity rate by less than one bit per block. The weak bound also covers zero
columns when summed. -/
theorem floorParityRate_error {n k : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d)
    {r : Fin k → ℝ} (hr : ∀ i, 0 ≤ r i) (hrd : ∀ i, r i ≤ d) :
    |payloadRate n (∑ i, (floorPayloadLength n d - floorPayloadLength n (r i))) -
      ((k : ℝ) * d - ∑ i, r i)| ≤ (k : ℝ) * (Real.log 2 / (n : ℝ)) := by
  let e := Real.log 2 / (n : ℝ)
  let l := floorPayloadLength n d
  let c := fun i => floorPayloadLength n (r i)
  let actual := fun i => payloadRate n (l - c i)
  have hpoint (i : Fin k) : d - r i - e ≤ actual i ∧ actual i ≤ d - r i + e := by
    have hl := floorPayloadLength_bounds hn hd
    have hc := floorPayloadLength_bounds hn (hr i)
    unfold actual
    rw [payloadRate_sub _ _ _ (floorPayloadLength_mono n (hrd i))]
    dsimp [e] at *
    constructor <;> linarith [hl.1, hl.2, hc.1, hc.2]
  have hLo := Finset.sum_le_sum (s := univ) (fun i _ => (hpoint i).1)
  have hHi := Finset.sum_le_sum (s := univ) (fun i _ => (hpoint i).2)
  change |payloadRate n (∑ i, (l - c i)) - ((k : ℝ) * d - ∑ i, r i)| ≤ (k : ℝ) * e
  rw [payloadRate_sum]
  change |(∑ i, actual i) - ((k : ℝ) * d - ∑ i, r i)| ≤ (k : ℝ) * e
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hLo hHi
  rw [abs_le]
  constructor <;> linarith

theorem payloadRate_mul (n a b : ℕ) :
    payloadRate n (a * b) = (a : ℝ) * payloadRate n b := by
  simp only [payloadRate, Nat.cast_mul, mul_div_assoc, mul_assoc]

/-- The achieved sum of the two destination payloads in every cell plus
the fresh payload loses at most one bit per rounded component per block. -/
theorem floorMessageRate_bounds {m k n : ℕ} (hn : 0 < n) {d z : ℝ}
    (hd : 0 ≤ d) (hz : 0 ≤ z) :
    let cells := 2 * (m : ℝ) * (k : ℝ)
    let msg := payloadRate n (2 * m * k * floorPayloadLength n d + floorPayloadLength n z)
    cells * d + z - (cells + 1) * (Real.log 2 / (n : ℝ)) ≤ msg ∧ msg ≤ cells * d + z := by
  dsimp only
  rw [payloadRate_add, payloadRate_mul n (2 * m * k)]
  push_cast
  let cells := 2 * (m : ℝ) * (k : ℝ)
  change cells * d + z - (cells + 1) * (Real.log 2 / (n : ℝ)) ≤
      cells * payloadRate n (floorPayloadLength n d) + payloadRate n (floorPayloadLength n z) ∧ _
  have hcells : 0 ≤ cells := by positivity
  obtain ⟨hl, hh⟩ := floorPayloadLength_bounds hn hd
  obtain ⟨zl, zh⟩ := floorPayloadLength_bounds hn hz
  have hcL := mul_le_mul_of_nonneg_left hl.le hcells
  have hcH := mul_le_mul_of_nonneg_left hh hcells
  constructor <;> linarith

/-- Fixed backed-off real targets and a common length threshold.
For every length past that threshold the integer allocation fits the
local links and parity link and approaches the desired sum rate. The
fresh target `z` can be chosen strictly below the Z capacity separately. -/
theorem exists_payloadRateSplit (m k : ℕ) {d j z ε : ℝ} {core : Fin k → ℝ}
    (hd : 0 < d) (hcore : ∀ i, 0 ≤ core i ∧ core i ≤ d)
    (hj : (k : ℝ) * d - (∑ i, core i) < j) (hz : 0 ≤ z) (hε : 0 < ε) :
    ∃ (d₀ : ℝ) (r : Fin k → ℝ) (N : ℕ),
      0 < d₀ ∧ d₀ < d ∧
      (∀ i, 0 ≤ r i ∧ r i ≤ d₀ ∧ r i ≤ core i ∧ (0 < core i → r i < core i)) ∧
      (k : ℝ) * d₀ - (∑ i, r i) < j ∧
      ∀ n : ℕ, N ≤ n →
        let l := floorPayloadLength n d₀
        let c := fun i => floorPayloadLength n (r i)
        let f := floorPayloadLength n z
        0 < n ∧ (∀ i, c i ≤ l ∧ payloadRate n (c i) ≤ r i) ∧ payloadRate n l < d ∧
        payloadRate n (∑ i, (l - c i)) < j ∧ payloadRate n f ≤ z ∧
        2 * (m : ℝ) * (k : ℝ) * d + z - ε ≤ payloadRate n (2 * m * k * l + f) := by
  let cells := 2 * (m : ℝ) * (k : ℝ)
  let gap := (k : ℝ) * d - ∑ i, core i
  have cells_nonneg : 0 ≤ cells := by positivity
  have total_nonneg : 0 ≤ cells * d := mul_nonneg cells_nonneg hd.le
  have gap_nonneg : 0 ≤ gap := by
    have h := Finset.sum_nonneg (s := univ) (fun i _ => sub_nonneg.mpr (hcore i).2)
    simpa [gap, Finset.sum_sub_distrib, nsmul_eq_mul] using h
  let t := min (1 / 2 : ℝ) ((ε / 2) / (cells * d + 1))
  have htPos : 0 < t := by
    dsimp only [t]
    exact lt_min (by norm_num) (by positivity)
  have htLt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htCost : t * (cells * d + 1) ≤ ε / 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let d₀ := (1 - t) * d
  let r := fun i => (1 - t) * core i
  have hbackoff : 0 < 1 - t := sub_pos.mpr htLt
  have hd₀ : 0 < d₀ := mul_pos hbackoff hd
  have hd₀d : d₀ < d := by
    dsimp [d₀]
    nlinarith [mul_pos htPos hd]
  have hr (i : Fin k) : 0 ≤ r i ∧ r i ≤ d₀ ∧ r i ≤ core i ∧ (0 < core i → r i < core i) := by
    refine ⟨mul_nonneg hbackoff.le (hcore i).1,
      mul_le_mul_of_nonneg_left (hcore i).2 hbackoff.le, ?_, ?_⟩
    · dsimp [r]
      nlinarith [mul_nonneg htPos.le (hcore i).1]
    · intro hi
      dsimp [r]
      nlinarith [mul_pos htPos hi]
  have hgap : (k : ℝ) * d₀ - (∑ i, r i) ≤ gap := by
    dsimp [d₀, r]
    rw [← Finset.mul_sum]
    change (k : ℝ) * ((1 - t) * d) - (1 - t) * (∑ i, core i) ≤ gap
    have h := mul_nonneg htPos.le gap_nonneg
    dsimp [gap] at h ⊢
    nlinarith
  let loss := min (ε / (2 * (cells + 1))) ((j - gap) / ((k : ℝ) + 1))
  have hloss : 0 < loss := lt_min (by positivity) (div_pos (sub_pos.mpr hj) (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / loss)
  refine ⟨d₀, r, N, hd₀, hd₀d, hr, hgap.trans_lt hj, ?_⟩
  intro n hn
  dsimp only
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : Real.log 2 / loss < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hnPos : 0 < (n : ℝ) := (div_pos hLog hloss).trans hnR
  have hnNat : 0 < n := by exact_mod_cast hnPos
  let q := Real.log 2 / (n : ℝ)
  have hq : q < loss := by
    apply (div_lt_iff₀ hnPos).mpr
    simpa [mul_comm] using (div_lt_iff₀ hloss).mp hnR
  have hqPos : 0 < q := div_pos hLog hnPos
  refine ⟨hnNat, fun i => ⟨floorPayloadLength_mono n (hr i).2.1,
     (floorPayloadLength_bounds hnNat (hr i).1).2⟩,
    ((floorPayloadLength_bounds hnNat hd₀.le).2).trans_lt hd₀d, ?_,
    (floorPayloadLength_bounds hnNat hz).2, ?_⟩
  · have hJ := floorParityRate_error hnNat hd₀.le (fun i => (hr i).1) (fun i => (hr i).2.1)
    have hJ' := (abs_le.mp hJ).2
    have hq' := hq.trans_le (min_le_right (ε / (2 * (cells + 1))) ((j - gap) / ((k : ℝ) + 1)))
    have hMargin := (lt_div_iff₀ (show 0 < (k : ℝ) + 1 by positivity)).mp hq'
    change _ ≤ (k : ℝ) * q at hJ'
    linarith
  · have hMsg := (floorMessageRate_bounds (m := m) (k := k) hnNat hd₀.le hz).1
    change cells * d₀ + z - (cells + 1) * q ≤ _ at hMsg
    have hq' := hq.trans_le (min_le_left (ε / (2 * (cells + 1))) ((j - gap) / ((k : ℝ) + 1)))
    have hMargin' := (lt_div_iff₀ (show 0 < 2 * (cells + 1) by positivity)).mp hq'
    have hMargin : (cells + 1) * q < ε / 2 := by nlinarith
    change cells * d + z - ε ≤ _
    have hLoss : cells * d - cells * d₀ ≤ ε / 2 := by
      dsimp [d₀]
      nlinarith
    linarith

end Networks
