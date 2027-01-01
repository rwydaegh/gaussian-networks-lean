import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Extracting a dot product from the middle digit of a packed natural-number product. -/

namespace Capacity.SOSDot

open scoped BigOperators

def base : ℕ := 2 ^ 96

def digit (a k : ℕ) : ℕ := (a >>> (96 * k)) % base

def sg (a b : ℕ) : ℕ := ((a * b) >>> 10656) % base

private theorem base_pos : 0 < base := by norm_num [base]

private theorem digit_eq_div (a k : ℕ) : digit a k = a / base ^ k % base := by
  rw [digit, Nat.shiftRight_eq_div_pow, base, pow_mul]

private theorem digit_succ (a k : ℕ) : digit a (k + 1) = digit (a / base) k := by
  rw [digit_eq_div, digit_eq_div, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm base]

private theorem digit_sum (n a : ℕ) (ha : a < base ^ n) :
    (∑ i : Fin n, digit a i.val * base ^ i.val) = a := by
  induction n generalizing a with
  | zero =>
    simp at ha
    simp [ha]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : a / base < base ^ n := by
      exact (Nat.div_lt_iff_lt_mul base_pos).2 (by simpa only [pow_succ] using ha)
    calc
      _ = a % base + (∑ i : Fin n, digit (a / base) i.val * base ^ i.val) * base := by
        simp only [Fin.val_zero, Fin.val_succ, digit_succ, pow_succ, Finset.sum_mul, mul_assoc]
        rw [digit_eq_div, pow_zero, Nat.div_one, Nat.mul_one]
      _ = a := by rw [ih _ hdiv, Nat.mul_comm (a / base), Nat.mod_add_div]

private theorem cell_le (a b : ℕ)
    (hda : ∀ i : Fin 112, digit a i.val < 2 ^ 40)
    (hdb : ∀ j : Fin 112, digit b j.val < 2 ^ 40)
    (i j : Fin 112) : digit a i.val * digit b j.val ≤ 2 ^ 80 := by
  calc
    _ ≤ 2 ^ 40 * 2 ^ 40 := Nat.mul_le_mul (Nat.le_of_lt (hda i)) (Nat.le_of_lt (hdb j))
    _ = _ := by rw [← pow_add]

/-- The factor indexed by `i` in the first input is paired with the factor at
`111 - i` in the second input. The digit bounds exclude carries into this digit. -/
theorem sg_eq (a b : ℕ) (ha : a < base ^ 112) (hb : b < base ^ 112)
    (hda : ∀ k : Fin 112, digit a k.val < 2 ^ 40)
    (hdb : ∀ k : Fin 112, digit b k.val < 2 ^ 40) :
    sg a b = ∑ k : Fin 112, digit a k.val * digit b (111 - k.val) := by
  let c (i j : Fin 112) := digit a i.val * digit b j.val
  let lo (i j : Fin 112) := if i.val + j.val < 111 then c i j * base ^ (i.val + j.val) else 0
  let mid (i j : Fin 112) := if i.val + j.val = 111 then c i j else 0
  let hi (i j : Fin 112) := if 111 < i.val + j.val then c i j * base ^ (i.val + j.val - 112) else 0
  let L := ∑ i : Fin 112, ∑ j : Fin 112, lo i j
  let M := ∑ i : Fin 112, ∑ j : Fin 112, mid i j
  let H := ∑ i : Fin 112, ∑ j : Fin 112, hi i j
  have hcell (i j : Fin 112) :
      c i j * base ^ (i.val + j.val) =
        lo i j + (mid i j * base ^ 111 + hi i j * base ^ 112) := by
    rcases lt_trichotomy (i.val + j.val) 111 with h | h | h
    · simp [lo, mid, hi, h, h.ne, not_lt_of_ge h.le]
    · simp [lo, mid, hi, h]
    · simp only [lo, mid, hi, not_lt_of_ge h.le, h.ne', h, ite_false, ite_true,
        zero_mul, zero_add]
      have hindex : 112 ≤ i.val + j.val := by omega
      rw [Nat.mul_assoc (c i j), Nat.pow_sub_mul_pow base hindex]
  have hpack : a * b = L + (M * base ^ 111 + H * base ^ 112) := by
    calc
      a * b = ∑ i : Fin 112, ∑ j : Fin 112, c i j * base ^ (i.val + j.val) := by
        rw [← digit_sum 112 a ha, ← digit_sum 112 b hb, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [c, pow_add]
        ac_rfl
      _ = _ := by
        simp only [hcell, Finset.sum_add_distrib, ← Finset.sum_mul, L, M, H]
  have hL : L < base ^ 111 := by
    calc
      L ≤ ∑ _i : Fin 112, ∑ _j : Fin 112, 2 ^ 80 * base ^ 110 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i.val + j.val < 111
        · simp only [lo, h, ite_true]
          exact Nat.mul_le_mul (cell_le a b hda hdb i j)
            (Nat.pow_le_pow_right base_pos (by omega))
        · simp [lo, h]
      _ = (112 * 112 * 2 ^ 80) * base ^ 110 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ac_rfl
      _ < base ^ 111 := by
        rw [pow_succ base 110, Nat.mul_comm (base ^ 110)]
        exact Nat.mul_lt_mul_of_pos_right (by norm_num [base]) (pow_pos base_pos _)
  have hM : M = ∑ i : Fin 112, digit a i.val * digit b (111 - i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    let j0 : Fin 112 := ⟨111 - i.val, by omega⟩
    have hej (j : Fin 112) : i.val + j.val = 111 ↔ j = j0 := by
      rw [Fin.ext_iff]
      change i.val + j.val = 111 ↔ j.val = 111 - i.val
      omega
    simp only [mid, hej, Finset.sum_ite_eq', Finset.mem_univ, ite_true, c, j0]
  have hMbase : M < base := by
    calc
      M ≤ ∑ _i : Fin 112, 2 ^ 80 := by
        rw [hM]
        apply Finset.sum_le_sum
        intro i _
        exact cell_le a b hda hdb i ⟨111 - i.val, by omega⟩
      _ < base := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num [base]
  have hshift : base ^ 111 = 2 ^ 10656 := by
    calc
      base ^ 111 = (2 : ℕ) ^ (96 * 111) := (pow_mul (2 : ℕ) 96 111).symm
      _ = _ := congrArg (fun k : ℕ => (2 : ℕ) ^ k) (by decide : 96 * 111 = 10656)
  set_option exponentiation.threshold 10656 in
    rw [sg, Nat.shiftRight_eq_div_pow, ← hshift, hpack, pow_succ base 111]
  have hreorder : M * base ^ 111 + H * (base ^ 111 * base) =
      base ^ 111 * (M + H * base) := by ring
  rw [hreorder, Nat.add_mul_div_left _ _ (pow_pos base_pos _),
    Nat.div_eq_of_lt hL, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hMbase, hM]

end Capacity.SOSDot
