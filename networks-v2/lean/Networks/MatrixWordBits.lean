import Networks.MatrixLowerClock
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

/-! Read a base-`2^k` digit as `k` bits in most-significant-first order. -/

namespace Networks.MatrixWord

open MatrixLowerClock
open scoped BigOperators

theorem prefixNumerator_congr {f g : ℕ → Bool} {k start : ℕ}
    (h : ∀ r < k, f (start + r) = g (start + r)) :
    prefixNumerator f k start = prefixNumerator g k start := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
    have h₀ : f start = g start := by simpa using h 0 (Nat.zero_lt_succ k)
    have h₁ (r : ℕ) (hr : r < k) : f (start + 1 + r) = g (start + 1 + r) := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 r] using h (r + 1) (by omega)
    rw [prefixNumerator, prefixNumerator, h₀, ih h₁]

theorem prefixNumerator_lt_pow (f : ℕ → Bool) (k start : ℕ) :
    prefixNumerator f k start < 2 ^ k := by
  induction k generalizing start with
  | zero => simp [prefixNumerator]
  | succ k ih =>
    have hb : bitValue (f start) ≤ 1 := by cases f start <;> decide
    have hb' := Nat.mul_le_mul_left (2 ^ k) hb
    have h := ih (start + 1)
    simp only [mul_one] at hb'
    rw [prefixNumerator, pow_succ]
    omega

theorem prefixNumerator_snoc (f : ℕ → Bool) (k start : ℕ) :
    prefixNumerator f (k + 1) start =
      2 * prefixNumerator f k start + bitValue (f (start + k)) := by
  induction k generalizing start with
  | zero => simp [prefixNumerator]
  | succ k ih =>
    change 2 ^ (k + 1) * bitValue (f start) + prefixNumerator f (k + 1) (start + 1) =
      2 * (2 ^ k * bitValue (f start) + prefixNumerator f k (start + 1)) +
        bitValue (f (start + (k + 1)))
    rw [ih (start + 1), show start + (k + 1) = start + 1 + k by omega, pow_succ]
    ring

/-- The weighted binary expansion of a prefix, in chronological order. -/
theorem prefixNumerator_eq_sum (f : ℕ → Bool) (k start : ℕ) :
    prefixNumerator f k start = ∑ r : Fin k, 2 ^ (k - 1 - r.val) * bitValue (f (start + r.val)) := by
  induction k generalizing start with
  | zero => simp [prefixNumerator]
  | succ k ih =>
    rw [prefixNumerator, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show k - (r.val + 1) = k - 1 - r.val by omega,
      show start + (r.val + 1) = start + 1 + r.val by omega]

/-- Bit `r` of a `k`-bit digit, counting from the most significant end. -/
def digitBits {k : ℕ} (a : Fin (2 ^ k)) (r : Fin k) : Bool :=
  a.val.testBit (k - 1 - r.val)

private theorem testBit_shift_one (a i : ℕ) : (a >>> 1).testBit i = a.testBit (i + 1) := by
  calc
    _ = (Nat.bit (a.testBit 0) (a >>> 1)).testBit (i + 1) :=
      (Nat.testBit_bit_succ i (a.testBit 0) (a >>> 1)).symm
    _ = _ := by rw [Nat.bit_testBit_zero_shiftRight_one]

private theorem prefixDigit_nat {a k : ℕ} (ha : a < 2 ^ k) :
    prefixNumerator (fun r => a.testBit (k - 1 - r)) k 0 = a := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simp at ha; omega
    simp [prefixNumerator, this]
  | succ k ih =>
    have ha' : a >>> 1 < 2 ^ k := by
      rw [Nat.shiftRight_one, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa only [pow_succ] using ha
    have hprefix : prefixNumerator (fun r => a.testBit (k + 1 - 1 - r)) k 0 =
        prefixNumerator (fun r => (a >>> 1).testBit (k - 1 - r)) k 0 := by
      apply prefixNumerator_congr
      intro r hr
      simp only [Nat.zero_add, testBit_shift_one]
      rw [show k + 1 - 1 - r = k - 1 - r + 1 by omega]
    rw [prefixNumerator_snoc, hprefix, ih ha']
    have he := Nat.bit_testBit_zero_shiftRight_one a
    have hz : k + 1 - 1 - (0 + k) = 0 := by omega
    rw [hz]
    cases hbit : a.testBit 0 <;> simpa [hbit, bitValue] using he

/-- Summing the MSB-first weighted bits recovers the original natural digit. -/
theorem digit_eq_sum {k : ℕ} (a : Fin (2 ^ k)) :
    a.val = ∑ r : Fin k, 2 ^ (k - 1 - r.val) * bitValue (digitBits a r) := by
  simpa only [prefixNumerator_eq_sum, Nat.zero_add, digitBits] using (prefixDigit_nat a.isLt).symm

theorem digit_eq_real_sum {k : ℕ} (a : Fin (2 ^ k)) :
    (a.val : ℝ) = ∑ r : Fin k, (2 : ℝ) ^ (k - 1 - r.val) * (bitValue (digitBits a r) : ℝ) := by
  exact_mod_cast digit_eq_sum a

private theorem digitBits_injective (k : ℕ) : Function.Injective (@digitBits k) := by
  intro a b hab
  apply Fin.ext
  rw [digit_eq_sum a, digit_eq_sum b, hab]

private def extendBits {k : ℕ} (b : Fin k → Bool) (r : ℕ) : Bool :=
  if h : r < k then b ⟨r, h⟩ else false

private def digitDecode {k : ℕ} (b : Fin k → Bool) : Fin (2 ^ k) :=
  ⟨prefixNumerator (extendBits b) k 0, prefixNumerator_lt_pow _ _ _⟩

private theorem digitDecode_digitBits {k : ℕ} (a : Fin (2 ^ k)) : digitDecode (digitBits a) = a := by
  apply Fin.ext
  change prefixNumerator (extendBits (digitBits a)) k 0 = a.val
  calc
    _ = prefixNumerator (fun r => a.val.testBit (k - 1 - r)) k 0 := by
      apply prefixNumerator_congr
      intro r hr
      simp [extendBits, digitBits, hr]
    _ = _ := prefixDigit_nat a.isLt

/-- Every length-`k` bit list is the encoding of one digit below `2^k`. -/
def digitEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) where
  toFun := digitBits
  invFun := digitDecode
  left_inv := digitDecode_digitBits
  right_inv b := by
    have hb := (Fintype.bijective_iff_injective_and_card (@digitBits k)).2
      ⟨digitBits_injective k, by simp⟩
    obtain ⟨a, rfl⟩ := hb.2 b
    rw [digitDecode_digitBits]

@[simp] theorem digitEquiv_apply {k : ℕ} (a : Fin (2 ^ k)) : digitEquiv k a = digitBits a := rfl

/-- Decode a finite bit list using any stream that supplies its bits at `start`. -/
theorem digitEquiv_symm_val {k : ℕ} (b : Fin k → Bool) (f : ℕ → Bool) (start : ℕ)
    (h : ∀ r : Fin k, f (start + r.val) = b r) :
    ((digitEquiv k).symm b).val = prefixNumerator f k start := by
  have he : digitBits ((digitEquiv k).symm b) = b := (digitEquiv k).apply_symm_apply b
  rw [digit_eq_sum, he, prefixNumerator_eq_sum]
  simp only [h]

/-- Test the chronological bit `r` of the integer encoded by the block. -/
theorem testBit_prefixNumerator (f : ℕ → Bool) (k start : ℕ) (r : Fin k) :
    (prefixNumerator f k start).testBit (k - 1 - r.val) = f (start + r.val) := by
  let b (i : Fin k) := f (start + i.val)
  have he : ((digitEquiv k).symm b).val = prefixNumerator f k start :=
    digitEquiv_symm_val b f start (fun _ => rfl)
  rw [← he]
  exact congrFun ((digitEquiv k).apply_symm_apply b) r

end Networks.MatrixWord
