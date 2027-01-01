import Capacity.SOSDot

/-! Signed rational dot products from positive and negative packed columns. -/
namespace Capacity.SOSSigned

open scoped BigOperators
open SOSDot

/-- The positive and negative parts of a column, packed in both index orders. -/
structure Col where
  fp : ℕ
  fn : ℕ
  rp : ℕ
  rn : ℕ

/-- Check the digit bounds and consistency of the two packing orders at an index. -/
def good (a : Col) (k : ℕ) : Bool :=
  let x := digit a.fp k
  let y := digit a.fn k
  x < 2 ^ 40 && y < 2 ^ 40 && x == digit a.rp (111 - k) && y == digit a.rn (111 - k)

/-- Check that all four packs fit in 112 digits. -/
def small (a : Col) : Bool :=
  a.fp < base ^ 112 && a.fn < base ^ 112 && a.rp < base ^ 112 && a.rn < base ^ 112

/-- The numerator of the dot product, extracted from four packed multiplications. -/
def dot (a b : Col) : ℤ :=
  Int.ofNat (sg a.fp b.rp + sg a.fn b.rn) - Int.ofNat (sg a.fp b.rn + sg a.fn b.rp)

/-- The rational entry represented by the signed pair of digits. -/
def entry (a : Col) (k : Fin 112) : ℚ :=
  ((digit a.fp k.val : ℚ) - (digit a.fn k.val : ℚ)) / 121000000

private theorem good_spec (a : Col) (k : ℕ) (h : good a k = true) :
    digit a.fp k < 2 ^ 40 ∧ digit a.fn k < 2 ^ 40 ∧
      digit a.fp k = digit a.rp (111 - k) ∧ digit a.fn k = digit a.rn (111 - k) := by
  simpa [good, and_assoc] using h

private theorem sg_eq_forward (a b r : ℕ) (ha : a < base ^ 112) (hr : r < base ^ 112)
    (hda : ∀ k : Fin 112, digit a k.val < 2 ^ 40)
    (hdb : ∀ k : Fin 112, digit b k.val < 2 ^ 40)
    (hrev : ∀ k : Fin 112, digit b k.val = digit r (111 - k.val)) :
    sg a r = ∑ k : Fin 112, digit a k.val * digit b k.val := by
  have hdr (k : Fin 112) : digit r k.val < 2 ^ 40 := by
    let j : Fin 112 := ⟨111 - k.val, by omega⟩
    have hj : 111 - j.val = k.val := by
      change 111 - (111 - k.val) = k.val
      omega
    rw [← hj, ← hrev]
    exact hdb j
  rw [sg_eq a r ha hr hda hdr]
  exact Finset.sum_congr rfl fun k _ => by rw [← hrev]

theorem dot_eq (a b : Col) (ha : small a = true) (hb : small b = true)
    (hga : ∀ k : Fin 112, good a k.val = true) (hgb : ∀ k : Fin 112, good b k.val = true) :
    (dot a b : ℚ) / 14641000000000000 = ∑ k : Fin 112, entry a k * entry b k := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ha hb
  have hpa (k : Fin 112) := (good_spec a k.val (hga k)).1
  have hna (k : Fin 112) := (good_spec a k.val (hga k)).2.1
  have hpb (k : Fin 112) := (good_spec b k.val (hgb k)).1
  have hnb (k : Fin 112) := (good_spec b k.val (hgb k)).2.1
  have hrpb (k : Fin 112) := (good_spec b k.val (hgb k)).2.2.1
  have hrnb (k : Fin 112) := (good_spec b k.val (hgb k)).2.2.2
  have hpp := sg_eq_forward a.fp b.fp b.rp ha.1 hb.2.2.1 hpa hpb hrpb
  have hnn := sg_eq_forward a.fn b.fn b.rn ha.2.1 hb.2.2.2 hna hnb hrnb
  have hpn := sg_eq_forward a.fp b.fn b.rn ha.1 hb.2.2.2 hpa hnb hrnb
  have hnp := sg_eq_forward a.fn b.fp b.rp ha.2.1 hb.2.2.1 hna hpb hrpb
  unfold dot entry
  rw [hpp, hnn, hpn, hnp]
  simp only [Int.ofNat_eq_natCast]
  push_cast
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, div_eq_mul_inv]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

end Capacity.SOSSigned
