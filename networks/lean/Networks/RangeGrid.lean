import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-! The eight-coordinate grid in the capacity range construction. -/

namespace Networks.Range

open scoped BigOperators

/-- Eight base-`2^h` digits, with leading zeros allowed. -/
abbrev GridDigits (h : ℕ) := Fin 8 → Fin (2 ^ h)

private def gridDigitList {h : ℕ} (J : GridDigits h) : List ℕ :=
  List.ofFn fun i => (J i).val

private theorem gridDigitList_bounds {h : ℕ} (J : GridDigits h) :
    (gridDigitList J).length = 8 ∧ ∀ x ∈ gridDigitList J, x < 2 ^ h := by
  simp only [gridDigitList, List.length_ofFn, true_and, List.forall_mem_ofFn_iff]
  exact fun i => (J i).isLt

private theorem gridDigitList_injective (h : ℕ) :
    Function.Injective (@gridDigitList h) := by
  intro J K heq
  have heq' := List.ofFn_injective heq
  funext i
  exact Fin.ext (congrFun heq' i)

private def gridDigitsOfList {h : ℕ} (L : List ℕ)
    (hL : L.length = 8 ∧ ∀ x ∈ L, x < 2 ^ h) : GridDigits h := fun i =>
  let k := Fin.cast hL.1.symm i
  ⟨L.get k, hL.2 _ (List.get_mem L k)⟩

private theorem gridDigitList_gridDigitsOfList {h : ℕ} (L : List ℕ)
    (hL : L.length = 8 ∧ ∀ x ∈ L, x < 2 ^ h) :
    gridDigitList (gridDigitsOfList L hL) = L := by
  unfold gridDigitList
  apply List.ext_getElem (by simp [hL.1])
  intro i hi _
  rw [List.getElem_ofFn]
  rfl

/-- The correspondence with the paper's integer index, least significant digit first. -/
def gridDigitsEquiv (h : ℕ) (hh : 16 ≤ h) : GridDigits h ≃ Fin (2 ^ (8 * h)) := by
  have hb : 1 < (2 : ℕ) ^ h := one_lt_pow₀ (by decide) (by omega)
  have hp : (2 : ℕ) ^ (8 * h) = (2 ^ h) ^ 8 := by rw [Nat.mul_comm 8 h, pow_mul]
  have hj (j : Fin (2 ^ (8 * h))) : j.val < (2 ^ h) ^ 8 := hp ▸ j.isLt
  have hL (j : Fin (2 ^ (8 * h))) := Nat.mapsTo_digitsAppend hb 8 (hj j)
  refine {
    toFun := fun J => ⟨Nat.ofDigits (2 ^ h) (gridDigitList J),
      hp.symm ▸ Nat.mapsTo_ofDigits hb 8 (gridDigitList_bounds J)⟩
    invFun := fun j => gridDigitsOfList (Nat.digitsAppend (2 ^ h) 8 j.val) (hL j)
    left_inv := ?_
    right_inv := ?_ }
  · intro J
    apply gridDigitList_injective h
    change gridDigitList (gridDigitsOfList _ _) = _
    rw [gridDigitList_gridDigitsOfList]
    exact (Nat.setInvOn_digitsAppend_ofDigits hb 8).1 (gridDigitList_bounds J)
  · intro j
    apply Fin.ext
    change Nat.ofDigits (2 ^ h) (gridDigitList (gridDigitsOfList _ _)) = j.val
    rw [gridDigitList_gridDigitsOfList]
    exact (Nat.setInvOn_digitsAppend_ofDigits hb 8).2 (hj j)

noncomputable section

/-- The displacement of the first coordinate at level `h`. -/
def gridMu (h : ℕ) : ℝ := 1 / 2 ^ h

/-- The spacing between consecutive digits at level `h`. -/
def gridDelta (h : ℕ) : ℝ := gridMu h ^ 2 / 4

/-- The horizontal coordinates of the base of a segment. -/
def gridPoint (h : ℕ) (J : GridDigits h) (i : Fin 8) : ℝ :=
  1 / 2 + (if i = 0 then gridMu h else 0) + gridDelta h * (J i).val

/-- The squared Euclidean distance between horizontal coordinates. -/
def gridDistSq (x x' : Fin 8 → ℝ) : ℝ := ∑ i, (x i - x' i) ^ 2

theorem gridMu_pos (h : ℕ) : 0 < gridMu h := by
  unfold gridMu
  positivity

theorem gridMu_antitone : Antitone gridMu := by
  intro h k hhk
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hhk)

private theorem gridMu_succ (h : ℕ) : gridMu (h + 1) = gridMu h / 2 := by
  simp only [gridMu, pow_succ]
  field_simp

theorem gridDelta_pos (h : ℕ) : 0 < gridDelta h := by
  have hm := gridMu_pos h
  unfold gridDelta
  positivity

theorem gridDelta_antitone : Antitone gridDelta := by
  intro h k hhk
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (gridMu_pos k).le (gridMu_antitone hhk) 2) (by norm_num)

private theorem digitOffset_lt (h : ℕ) (j : Fin (2 ^ h)) :
    gridDelta h * (j.val : ℝ) < gridMu h / 4 := by
  have hj : (j.val : ℝ) < (2 : ℝ) ^ h := by exact_mod_cast j.isLt
  calc
    gridDelta h * (j.val : ℝ) < gridDelta h * (2 : ℝ) ^ h :=
      mul_lt_mul_of_pos_left hj (gridDelta_pos h)
    _ = gridMu h / 4 := by
      unfold gridDelta gridMu
      field_simp

private theorem gridPoint_ge_half (h : ℕ) (J : GridDigits h) (i : Fin 8) :
    1 / 2 ≤ gridPoint h J i := by
  have hd : 0 ≤ gridDelta h * ((J i).val : ℝ) :=
    mul_nonneg (gridDelta_pos h).le (by positivity)
  unfold gridPoint
  split <;> linarith [gridMu_pos h]

private theorem gridPoint_le_offset (h : ℕ) (J : GridDigits h) (i : Fin 8) :
    gridPoint h J i ≤ 1 / 2 + (5 / 4) * gridMu h := by
  unfold gridPoint
  split <;> linarith [gridMu_pos h, digitOffset_lt h (J i)]

/-- All grid coordinates lie in a fixed closed subinterval of `(0,1)`. -/
theorem gridPoint_mem_Icc (h : ℕ) (J : GridDigits h) (hh : 16 ≤ h) (i : Fin 8) :
    gridPoint h J i ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := by
  refine ⟨gridPoint_ge_half h J i, (gridPoint_le_offset h J i).trans ?_⟩
  have hm := gridMu_antitone (show 3 ≤ h by omega)
  have h3 : gridMu 3 = 1 / 8 := by norm_num [gridMu]
  linarith

private theorem gridPoint_first_gap {h k : ℕ} (J : GridDigits h) (K : GridDigits k)
    (hhk : h < k) : gridDelta h ≤ gridPoint h J 0 - gridPoint k K 0 := by
  have hJ : 1 / 2 + gridMu h ≤ gridPoint h J 0 := by
    exact le_add_of_nonneg_right (mul_nonneg (gridDelta_pos h).le (by positivity))
  have hK := gridPoint_le_offset k K 0
  have hμ := gridMu_antitone (Nat.succ_le_of_lt hhk)
  rw [gridMu_succ] at hμ
  have hμone : gridMu h ≤ 1 := by
    simpa [gridMu] using gridMu_antitone (Nat.zero_le h)
  have hd : gridDelta h ≤ gridMu h / 4 := by
    unfold gridDelta
    rw [sq]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (gridMu_pos h).le hμone) (by norm_num)
  linarith [gridMu_pos h]

private theorem gridPoint_digit_gap {h : ℕ} (J K : GridDigits h) (i : Fin 8)
    (hJK : (J i).val < (K i).val) : gridDelta h ≤ gridPoint h K i - gridPoint h J i := by
  have hd : (J i).val + 1 ≤ (K i).val := hJK
  have hd' : ((J i).val : ℝ) + 1 ≤ ((K i).val : ℝ) := by exact_mod_cast hd
  unfold gridPoint
  linarith [mul_le_mul_of_nonneg_left hd' (gridDelta_pos h).le]

private theorem gridDistSq_coord {x x' : Fin 8 → ℝ} (i : Fin 8) {d : ℝ}
    (hd : 0 ≤ d) (hgap : d ≤ x i - x' i ∨ d ≤ x' i - x i) :
    d ^ 2 ≤ gridDistSq x x' := by
  unfold gridDistSq
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (x i - x' i) ^ 2)
    (fun j _ => sq_nonneg (x j - x' j)) (Finset.mem_univ i))
  rcases hgap with hgap | hgap
  · exact pow_le_pow_left₀ hd hgap 2
  · calc
      d ^ 2 ≤ (x' i - x i) ^ 2 := pow_le_pow_left₀ hd hgap 2
      _ = (x i - x' i) ^ 2 := by ring

/-- Distinct grid sites are separated by the coarser of their two digit spacings. -/
theorem gridDistSq_lower (h k : ℕ) (J : GridDigits h) (K : GridDigits k)
    (_hh : 16 ≤ h) (_hk : 16 ≤ k)
    (hne : (⟨h, J⟩ : Sigma GridDigits) ≠ ⟨k, K⟩) :
    gridDelta (min h k) ^ 2 ≤ gridDistSq (gridPoint h J) (gridPoint k K) := by
  by_cases hhk : h = k
  · subst k
    rw [min_self]
    have hJK : J ≠ K := fun heq => hne (congrArg (Sigma.mk h) heq)
    obtain ⟨i, hi⟩ := not_forall.mp (fun heq => hJK (funext heq))
    have hi' : (J i).val ≠ (K i).val := fun heq => hi (Fin.ext heq)
    apply gridDistSq_coord i (gridDelta_pos h).le
    rcases lt_or_gt_of_ne hi' with hlt | hgt
    · exact Or.inr (gridPoint_digit_gap J K i hlt)
    · exact Or.inl (gridPoint_digit_gap K J i hgt)
  · rcases lt_or_gt_of_ne hhk with hlt | hgt
    · rw [min_eq_left hlt.le]
      exact gridDistSq_coord 0 (gridDelta_pos h).le (Or.inl (gridPoint_first_gap J K hlt))
    · rw [min_eq_right hgt.le]
      exact gridDistSq_coord 0 (gridDelta_pos k).le (Or.inr (gridPoint_first_gap K J hgt))

end

end Networks.Range
