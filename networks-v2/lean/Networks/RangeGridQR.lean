import Networks.RangeContacts
import Networks.RangeRational
import Mathlib.Data.List.GetD

/-! Computable rational coordinates of the indexed grid. -/

namespace Networks.Range

open scoped BigOperators

private def indexAtLevel (h : ℕ) (hh : 16 ≤ h) (j : Fin (2 ^ (8 * h))) : GridIndex :=
  ⟨⟨h, (gridDigitsEquiv h hh).symm j⟩, hh⟩

@[simp] private theorem indexAtLevel_numerator (h : ℕ) (hh : 16 ≤ h)
    (j : Fin (2 ^ (8 * h))) : gridNumerator (indexAtLevel h hh j) = j.val :=
  congrArg Fin.val ((gridDigitsEquiv h hh).apply_symm_apply j)

/-- Select a grid site from a pair of integers. Clamp the level below at `N`
and reduce the numerator modulo the number of grid sites at that level. -/
def selectIndex (N : ℕ) (hN : 16 ≤ N) (p : ℕ × ℕ) : GridIndex :=
  let h := max N p.1
  indexAtLevel h (hN.trans (le_max_left _ _))
    ⟨p.2 % (2 ^ (8 * h)), Nat.mod_lt _ (by positivity)⟩

@[simp] theorem selectIndex_level (N : ℕ) (hN : 16 ≤ N) (p : ℕ × ℕ) :
    (selectIndex N hN p).1.1 = max N p.1 := rfl

@[simp] theorem selectIndex_numerator_mod (N : ℕ) (hN : 16 ≤ N) (p : ℕ × ℕ) :
    gridNumerator (selectIndex N hN p) = p.2 % (2 ^ (8 * max N p.1)) := by
  simp [selectIndex]

private theorem indexAtLevel_gridNumerator (q : GridIndex) :
    indexAtLevel q.1.1 q.2 ⟨gridNumerator q, (gridDigitsEquiv q.1.1 q.2 q.1.2).isLt⟩ = q := by
  rcases q with ⟨⟨h, J⟩, hh⟩
  change indexAtLevel h hh (gridDigitsEquiv h hh J) = _
  simp [indexAtLevel]

/-- Every grid site at level at least `N` is represented by its own encoding. -/
theorem selectIndex_gridNumerator (N : ℕ) (hN : 16 ≤ N) (q : GridIndex)
    (hq : N ≤ q.1.1) : selectIndex N hN (q.1.1, gridNumerator q) = q := by
  have hj : gridNumerator q < 2 ^ (8 * q.1.1) := (gridDigitsEquiv q.1.1 q.2 q.1.2).isLt
  suffices ∀ (h : ℕ) (hh : 16 ≤ h), h = q.1.1 →
      indexAtLevel h hh ⟨gridNumerator q % (2 ^ (8 * h)), Nat.mod_lt _ (by positivity)⟩ = q from
    this _ _ (max_eq_right hq)
  rintro _ hh rfl
  simpa only [Nat.mod_eq_of_lt hj] using indexAtLevel_gridNumerator q

/-- The selector preserves a numerator already in range. -/
theorem selectIndex_numerator (N : ℕ) (hN : 16 ≤ N) (p : ℕ × ℕ)
    (hp : N ≤ p.1) (hj : p.2 < 2 ^ (8 * p.1)) :
    gridNumerator (selectIndex N hN p) = p.2 := by
  rw [selectIndex_numerator_mod, max_eq_right hp, Nat.mod_eq_of_lt hj]

private theorem indexAtLevel_digit (h : ℕ) (hh : 16 ≤ h) (j : Fin (2 ^ (8 * h)))
    (i : Fin 8) : ((indexAtLevel h hh j).1.2 i).val = j.val / (2 ^ h) ^ i.val % (2 ^ h) := by
  have hb : 1 < (2 : ℕ) ^ h := one_lt_pow₀ (by decide) (by omega)
  have hj : j.val < ((2 : ℕ) ^ h) ^ 8 := by
    rw [← pow_mul, Nat.mul_comm h 8]
    exact j.isLt
  have hL := Nat.length_digitsAppend hb 8 hj
  have hi : i.val < (Nat.digitsAppend (2 ^ h) 8 j.val).length := hL.symm ▸ i.isLt
  change (Nat.digitsAppend (2 ^ h) 8 j.val)[i.val]'hi = _
  rw [← List.getD_eq_getElem (Nat.digitsAppend (2 ^ h) 8 j.val) 0 hi,
    Nat.digitsAppend, ← Nat.getD_digits _ _ hb]
  by_cases hi' : i.val < (Nat.digits (2 ^ h) j.val).length
  · rw [List.getD_append _ _ _ _ hi']
  · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt hi'),
      List.getD_eq_default _ _ (Nat.le_of_not_gt hi')]
    simp [List.getD_eq_getElem?_getD]

private theorem pow_comp : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp

/-- The level and numerator of the selected grid site are uniformly computable. -/
theorem selectIndex_level_comp (N : ℕ) (hN : 16 ≤ N) :
    Computable (fun p => (selectIndex N hN p).1.1) :=
  Primrec.nat_max.to_comp.comp (Computable.const N) Computable.fst

theorem selectIndex_numerator_comp (N : ℕ) (hN : 16 ≤ N) :
    Computable (fun p => gridNumerator (selectIndex N hN p)) := by
  have hh := selectIndex_level_comp N hN
  have he := Primrec.nat_mul.to_comp.comp (Computable.const 8) hh
  exact (Primrec.nat_mod.to_comp.comp Computable.snd
    (pow_comp.comp (Computable.const 2) he)).of_eq fun p => (selectIndex_numerator_mod N hN p).symm

theorem selectIndex_digit_comp (N : ℕ) (hN : 16 ≤ N) (i : Fin 8) :
    Computable (fun p => ((selectIndex N hN p).1.2 i).val) := by
  have hb := pow_comp.comp (Computable.const 2) (selectIndex_level_comp N hN)
  have hplace := pow_comp.comp hb (Computable.const i.val)
  have hquot := Primrec.nat_div.to_comp.comp (selectIndex_numerator_comp N hN) hplace
  apply (Primrec.nat_mod.to_comp.comp hquot hb).of_eq
  intro p
  rw [selectIndex_numerator_mod]
  exact (indexAtLevel_digit (max N p.1) (hN.trans (le_max_left _ _))
    ⟨p.2 % (2 ^ (8 * max N p.1)), Nat.mod_lt _ (by positivity)⟩ i).symm

/-- All grid scales at a selected level are uniformly rational and computable. -/
theorem selectIndex_mu_qr (N : ℕ) (hN : 16 ≤ N) :
    QR (fun p => gridMu (selectIndex N hN p).1.1) := by
  simpa only [gridMu, Rat.cast_one, Rat.cast_ofNat] using
    (QR.const 1).div ((QR.const 2).natPow (selectIndex_level_comp N hN))

theorem selectIndex_delta_qr (N : ℕ) (hN : 16 ≤ N) :
    QR (fun p => gridDelta (selectIndex N hN p).1.1) := by
  simpa only [gridDelta, Rat.cast_ofNat] using ((selectIndex_mu_qr N hN).pow 2).div (QR.const 4)

theorem selectIndex_epsilon_qr (N : ℕ) (hN : 16 ≤ N) :
    QR (fun p => gridEpsilon (selectIndex N hN p).1.1) :=
  (selectIndex_mu_qr N hN).pow 5

/-- Each horizontal coordinate is uniformly rational and computable. -/
theorem selectIndex_point_qr (N : ℕ) (hN : 16 ≤ N) (i : Fin 8) :
    QR (fun p => gridIndexPoint (selectIndex N hN p) i) := by
  have hhalf : QR (fun _ : ℕ × ℕ => (1 / 2 : ℝ)) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (QR.const (α := ℕ × ℕ) (1 / 2))
  have hdigit := (selectIndex_delta_qr N hN).mul (QR.natCast (selectIndex_digit_comp N hN i))
  by_cases hi : i = 0
  · simpa only [gridIndexPoint, gridPoint, ite_eq_left hi] using (hhalf.add (selectIndex_mu_qr N hN)).add hdigit
  · simpa only [gridIndexPoint, gridPoint, ite_eq_right hi, add_zero] using hhalf.add hdigit

/-- The vertical coordinate of the segment base is uniformly rational and computable. -/
theorem selectIndex_base_qr (N : ℕ) (hN : 16 ≤ N) :
    QR (fun p => (gridSegmentPoint (selectIndex N hN p) 0).2) := by
  have hbase : QR (fun _ : ℕ × ℕ => (3 / 4 : ℝ)) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (QR.const (α := ℕ × ℕ) (3 / 4))
  have hsquares := QR.sum8 (fun i => (selectIndex_point_qr N hN i).pow 2)
  apply (hbase.sub (hsquares.div (QR.const 32))).congr
  intro p
  change 3 / 4 - (∑ i, (gridIndexPoint (selectIndex N hN p) i) ^ 2) / ((32 : ℚ) : ℝ) =
    3 / 4 - (∑ i, (gridIndexPoint (selectIndex N hN p) i) ^ 2) / 32 +
      gridEpsilon (selectIndex N hN p).1.1 * 0
  simp

/-- A rational segment parameter gives a rational vertical coordinate. -/
theorem selectIndex_segment_qr {α : Type} [Primcodable α] (N : ℕ) (hN : 16 ≤ N)
    {p : α → ℕ × ℕ} (hp : Computable p) {z : α → ℝ} (hz : QR z) :
    QR (fun a => (gridSegmentPoint (selectIndex N hN (p a)) (z a)).2) := by
  apply ((selectIndex_base_qr N hN).comp hp).add
    (((selectIndex_epsilon_qr N hN).comp hp).mul hz) |>.congr
  intro a
  change
    (3 / 4 - (∑ i, (gridIndexPoint (selectIndex N hN (p a)) i) ^ 2) / 32 +
      gridEpsilon (selectIndex N hN (p a)).1.1 * 0) + gridEpsilon (selectIndex N hN (p a)).1.1 * z a =
    3 / 4 - (∑ i, (gridIndexPoint (selectIndex N hN (p a)) i) ^ 2) / 32 +
      gridEpsilon (selectIndex N hN (p a)).1.1 * z a
  simp

namespace Contact

theorem horizontalRank_qr (N : ℕ) (hN : 16 ≤ N) (L : ℕ) (i : Fin 8) :
    QR (fun p => horizontalRank L (selectIndex N hN p) i) := by
  simpa only [horizontalRank, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using
    (selectIndex_point_qr N hN i).div (QR.const (3 * L))

theorem verticalRank_qr (N : ℕ) (hN : 16 ≤ N) (L : ℕ) :
    QR (fun p => verticalRank L (selectIndex N hN p)) := by
  simpa only [verticalRank, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using
    (selectIndex_base_qr N hN).div (QR.const (3 * L))

end Contact

end Networks.Range
