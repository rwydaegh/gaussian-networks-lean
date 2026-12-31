import Capacity.Register
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic

/-! Walsh rows with positive padding, as used in the block-distance lemma. -/

namespace Capacity.Register

open Finset
open scoped BigOperators

noncomputable section

private abbrev Bits (m : ℕ) := Fin m → ZMod 2

private def dot {m : ℕ} (x y : Bits m) : ZMod 2 := ∑ j, x j * y j

private theorem card_bits (m : ℕ) : Fintype.card (Bits m) = 2 ^ m := by
  simp [Bits, Fintype.card_pi, ZMod.card]

private theorem bit_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have ha := ZMod.val_lt a
  have h : a.val = 0 ∨ a.val = 1 := by omega
  rcases h with h | h
  · exact Or.inl (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
  · exact Or.inr (ZMod.val_injective 2 (h.trans (ZMod.val_one'' (by decide)).symm))

private theorem dot_add_right {m : ℕ} (x y z : Bits m) :
    dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

private theorem dot_sub_left {m : ℕ} (x y z : Bits m) :
    dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

private theorem dot_flip {m : ℕ} {x : Bits m} (hx : x ≠ 0) :
    ∃ e : Bits m, dot x e = 1 := by
  classical
  have h : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j, hj⟩ := h
  refine ⟨Pi.single j 1, ?_⟩
  have hj' : x j = 1 := (bit_zero_or_one (x j)).resolve_left hj
  rw [dot, sum_eq_single j]
  · simp [hj']
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private theorem half_dot_ones {m : ℕ} {x : Bits m} (hx : x ≠ 0) :
    2 * (univ.filter fun y => dot x y = 1).card = 2 ^ m := by
  classical
  obtain ⟨e, he⟩ := dot_flip hx
  have h_flip : ∀ a : ZMod 2, a = 1 ↔ ¬ a + 1 = 1 := by
    intro a
    rcases bit_zero_or_one a with h | h
    · simp [h]
    · rw [h]
      decide
  have h_card :
      (univ.filter fun y => dot x y = 1).card = (univ.filter fun y => ¬dot x y = 1).card := by
    apply card_bijective (fun y : Bits m => y + e) (Equiv.addRight e).bijective
    intro y
    simpa only [mem_filter, mem_univ, true_and, dot_add_right, he] using h_flip (dot x y)
  have h_split := card_filter_add_card_filter_not (s := (univ : Finset (Bits m)))
    (fun y => dot x y = 1)
  rw [← h_card, ← two_mul, ← Fintype.card, card_bits] at h_split
  exact h_split

private def sign (a : ZMod 2) : ℝ := if a = 1 then -1 else 1

private theorem sign_values (a : ZMod 2) : sign a = 1 ∨ sign a = -1 := by
  by_cases h : a = 1 <;> simp [sign, h]

private theorem sign_ne_iff (a b : ZMod 2) : sign a ≠ sign b ↔ a - b = 1 := by
  have h_neg : (0 : ZMod 2) - 1 = 1 := by decide
  rcases bit_zero_or_one a with h | h <;> rcases bit_zero_or_one b with h' | h' <;>
    rw [h, h'] <;> simp only [sign, zero_ne_one, eq_self, ite_false, ite_true,
      sub_self, sub_zero, h_neg] <;> norm_num

private def paddedSign {m b r : ℕ} (columns : Bits m ≃ Fin b) (_hb : b ≤ r)
    (x : Bits m) (a : Fin r) : ℝ :=
  if ha : a.val < b then sign (dot x (columns.symm ⟨a.val, ha⟩)) else 1

private theorem paddedSign_values {m b r : ℕ} (columns : Bits m ≃ Fin b)
    (hb : b ≤ r) (x : Bits m) (a : Fin r) :
    paddedSign columns hb x a = 1 ∨ paddedSign columns hb x a = -1 := by
  unfold paddedSign
  split
  · exact sign_values _
  · exact Or.inl rfl

private theorem paddedSign_zero {m b r : ℕ} (columns : Bits m ≃ Fin b)
    (hb : b ≤ r) (a : Fin r) : paddedSign columns hb 0 a = 1 := by
  simp [paddedSign, dot, sign]

private theorem padded_card_disagreements {m b r : ℕ} (columns : Bits m ≃ Fin b)
    (hb : b ≤ r) {x z : Bits m} (hxz : x ≠ z) :
    2 * (rowDisagreements (paddedSign columns hb x) (paddedSign columns hb z)).card = 2 ^ m := by
  classical
  let s := univ.filter fun y : Bits m => dot (x - z) y = 1
  let t := rowDisagreements (paddedSign columns hb x) (paddedSign columns hb z)
  have h_card : s.card = t.card := by
    apply card_bij (fun y _ => Fin.castLE hb (columns y))
    · intro y hy
      have hyb : (Fin.castLE hb (columns y)).val < b := (columns y).isLt
      change Fin.castLE hb (columns y) ∈ univ.filter
        (fun a => paddedSign columns hb x a ≠ paddedSign columns hb z a)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [paddedSign, dite_eq_left hyb, sign_ne_iff]
      change dot x (columns.symm (columns y)) - dot z (columns.symm (columns y)) = 1
      simpa [s, dot_sub_left] using hy
    · intro a _ b _ hab
      exact columns.injective (Fin.castLE_injective hb hab)
    · intro a ha
      have ha' : paddedSign columns hb x a ≠ paddedSign columns hb z a := by
        simpa [t, rowDisagreements] using ha
      have hab : a.val < b := by
        by_contra h
        exact ha' (by simp [paddedSign, h])
      refine ⟨columns.symm ⟨a.val, hab⟩, ?_, ?_⟩
      · simpa [s, paddedSign, hab, sign_ne_iff, dot_sub_left] using ha'
      · exact Fin.ext (by simp)
  rw [← h_card]
  exact half_dot_ones (sub_ne_zero.mpr hxz)

private theorem padded_card_negative {m b r : ℕ} (columns : Bits m ≃ Fin b)
    (hb : b ≤ r) {x : Bits m} (hx : x ≠ 0) :
    2 * (negativeSigns (paddedSign columns hb x)).card = 2 ^ m := by
  have h : negativeSigns (paddedSign columns hb x) =
      rowDisagreements (paddedSign columns hb x) (paddedSign columns hb 0) := by
    ext a
    simp only [negativeSigns, rowDisagreements, mem_filter, mem_univ, true_and, paddedSign_zero]
    rcases paddedSign_values columns hb x a with h | h <;> norm_num [h]
  rw [h]
  exact padded_card_disagreements columns hb hx

/-- The nonzero Walsh rows padded to length r satisfy the sign hypotheses of the
register estimate. The Walsh order is the largest power of two at most r. -/
theorem exists_walsh_signs (n r : ℕ) (hn : 8 * n ≤ r) (hr : 8 ≤ r) :
    ∃ w : Fin n → Fin r → ℝ,
      (∀ i a, w i a = 1 ∨ w i a = -1) ∧
      (∀ i j, i ≠ j → r ≤ 4 * (rowDisagreements (w i) (w j)).card) ∧
      (∀ i j, r * r ≤ 4 * (offDisagreements (w i) (w j)).card) := by
  classical
  let m := Nat.log 2 r
  let b := 2 ^ m
  have hb : b ≤ r := Nat.pow_log_le_self _ (by omega)
  have hrb : r < 2 * b := by
    simpa only [Nat.succ_eq_add_one, pow_succ, Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (b := 2) (by decide) r
  have hn' : n ≤ b - 1 := by omega
  have h_nonzero : Fintype.card {x : Bits m // x ≠ 0} = b - 1 := by
    rw [Fintype.card_subtype_compl (fun x : Bits m => x = 0), Fintype.card_subtype_eq, card_bits]
  let columns : Bits m ≃ Fin b := Fintype.equivFinOfCardEq (card_bits m)
  let row : Fin n ↪ {x : Bits m // x ≠ 0} :=
    (Fin.castLEEmb hn').trans (Fintype.equivFinOfCardEq h_nonzero).symm.toEmbedding
  let w (i : Fin n) : Fin r → ℝ := paddedSign columns hb (row i).val
  have hsign (i : Fin n) (a : Fin r) : w i a = 1 ∨ w i a = -1 :=
    paddedSign_values columns hb _ _
  have hneg (i : Fin n) : 2 * (negativeSigns (w i)).card = b :=
    padded_card_negative columns hb (row i).prop
  refine ⟨w, hsign, ?_, ?_⟩
  · intro i j hij
    have hne : (row i).val ≠ (row j).val :=
      fun h => hij (row.injective (Subtype.ext h))
    have hdist : 2 * (rowDisagreements (w i) (w j)).card = b :=
      padded_card_disagreements columns hb hne
    omega
  · intro i j
    have hi := hneg i
    have hj := hneg j
    have he : (negativeSigns (w j)).card = (negativeSigns (w i)).card := by omega
    have hlo : r ≤ 4 * (negativeSigns (w i)).card := by omega
    have hhi : 2 * (negativeSigns (w i)).card ≤ r := by omega
    simpa only [Fintype.card_fin] using
      offDisagreements_of_negative_fraction (w i) (w j) (hsign i) (hsign j)
        (by simpa only [Fintype.card_fin] using hr) he
        (by simpa only [Fintype.card_fin] using hlo)
        (by simpa only [Fintype.card_fin] using hhi)

end

end Capacity.Register
