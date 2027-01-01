import Networks.GraphUpper

/-!
For a single question we control all compressions by the projection defect
charged to that question. Only the palette size enters the constants.
-/

noncomputable section

namespace Networks.Packing

open Matrix Capacity.Edge Expansion.Projection GraphUpper
open scoped Classical

variable {B : Type} {k n : ℕ}

/-- The clique and incidence estimates within one question. The palette has
`k` colors, so each clique has `k+1` slots. Colors missing from this question
give extra filler slots in addition to the last slot. -/
structure Local (color : B → Fin k) (A : Fin (k+1) → Assignment (Fin n))
    (P : Fin (k+1) → Fin (k+1) → Assignment (Fin n)) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  injective : Function.Injective color
  anchor_sum : sqNorm ((∑ t, (A t).val) - 1) ≤ D
  copy_sum : ∀ t, sqNorm ((∑ s, (P t s).val) - 1) ≤ D
  anchor_pair : ∀ t s, t ≠ s → sqNorm ((A t).val * (A s).val) ≤ D
  copy_pair : ∀ t s r, s ≠ r → sqNorm ((P t s).val * (P t r).val) ≤ D
  filler : ∀ t s, (¬ ∃ b, (color b).castSucc = s) → sqNorm ((A t).val * (P t s).val) ≤ D
  off : ∀ t b s, s ≠ t → s ≠ t.succAbove (color b) →
    sqNorm ((P t (color b).castSucc).val * (A s).val) ≤ D

namespace Local

variable {color : B → Fin k} {A : Fin (k+1) → Assignment (Fin n)}
    {P : Fin (k+1) → Fin (k+1) → Assignment (Fin n)} {D : ℝ}

private theorem slot_sum (U : Finset (Fin (k+1))) (M : Fin (k+1) → Matrix (Fin n) (Fin n) ℝ)
    (hD : 0 ≤ D) (hM : ∀ s ∈ U, sqNorm (M s) ≤ D) :
    sqNorm (∑ s ∈ U, M s) ≤ ((k + 1 : ℕ) : ℝ)^2 * D := by
  have hc : U.card ≤ k + 1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ U
  have hu : (U.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  exact (sqNorm_sum_bound U M hM).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2) hD)

/-- The anchor clique restricts an answer to its two permitted anchors. -/
theorem anchor_support (h : Local color A P D) (t : Fin (k+1)) (b : B) :
    sqNorm ((1 - (A t).val - (A (t.succAbove (color b))).val) *
      (P t (color b).castSucc).val) ≤ (2 + 2 * ((k + 1 : ℕ) : ℝ)^2) * D := by
  let r := t.succAbove (color b)
  let X := P t (color b).castSucc
  let U := ((Finset.univ : Finset (Fin (k+1))).erase t).erase r
  have hr : r ≠ t := Fin.succAbove_ne _ _
  have hsum1 : (∑ s ∈ (Finset.univ : Finset (Fin (k+1))).erase t, (A s).val) +
      (A t).val = ∑ s, (A s).val :=
    Finset.sum_erase_add _ _ (Finset.mem_univ t)
  have hsum2 : (∑ s ∈ U, (A s).val) + (A r).val =
      ∑ s ∈ (Finset.univ : Finset (Fin (k+1))).erase t, (A s).val :=
    Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  have he : (1 - (A t).val - (A r).val) * X.val =
      -(((∑ s, (A s).val) - 1) * X.val) + ∑ s ∈ U, (A s).val * X.val := by
    rw [← hsum1, ← hsum2]
    simp only [← Finset.sum_mul]
    noncomm_ring
  have hc := (right_contract ((∑ s, (A s).val) - 1) X).trans h.anchor_sum
  have hs : sqNorm (∑ s ∈ U, (A s).val * X.val) ≤ ((k + 1 : ℕ) : ℝ)^2 * D := by
    apply slot_sum _ _ h.nonneg
    intro s hs
    obtain ⟨hsr, hs'⟩ := Finset.mem_erase.mp hs
    have hst := (Finset.mem_erase.mp hs').1
    rw [← sqNorm_transpose, transpose_mul, (A s).property.1, X.property.1]
    exact h.off t b s hst hsr
  change sqNorm ((1 - (A t).val - (A r).val) * X.val) ≤ _
  rw [he]
  have hadd := sqNorm_add_le (-(((∑ s, (A s).val) - 1) * X.val))
    (∑ s ∈ U, (A s).val * X.val)
  rw [sqNorm_neg] at hadd
  linarith only [hadd, hc, hs]

/-- Every other slot meets an edge at the common or the private anchor. -/
theorem private_block (h : Local color A P D) (t : Fin (k+1)) (b : B) :
    sqNorm ((A t).val * (P t (color b).castSucc).val *
      (A (t.succAbove (color b))).val) ≤ (3 * (((k + 1 : ℕ) : ℝ)^2 + 2)) * D := by
  let r := t.succAbove (color b)
  have hr : r ≠ t := Fin.succAbove_ne _ _
  have ho : ∀ s, s ≠ (color b).castSucc →
      sqNorm ((A t).val * (P t s).val * (A r).val) ≤ D := by
    intro s hs
    by_cases hf : ∃ c, (color c).castSucc = s
    · obtain ⟨c, rfl⟩ := hf
      have hpr : r ≠ t.succAbove (color c) :=
        fun he => hs (congrArg Fin.castSucc (Fin.succAbove_right_injective he).symm)
      rw [Matrix.mul_assoc]
      exact (left_contract _ _).trans (h.off t c r hr hpr)
    · exact (right_contract _ _).trans (h.filler t s hf)
  simpa only [Fintype.card_fin] using isolate_clique (A t) (A r) (P t)
    (color b).castSucc h.nonneg (h.copy_sum t) ho (h.anchor_pair t r hr.symm)

/-- Each answer almost preserves the anchor from the same copy. -/
theorem leakage (h : Local color A P D) (t : Fin (k+1)) (b : B) :
    sqNorm ((1 - (A t).val) * (P t (color b).castSucc).val * (A t).val) ≤
      (10 * ((k + 1 : ℕ) : ℝ)^2 + 16) * D := by
  let C := A t
  let Y := A (t.succAbove (color b))
  let X := P t (color b).castSucc
  have h1 := (right_contract ((1 - C.val - Y.val) * X.val) C).trans (h.anchor_support t b)
  have h2 : sqNorm (Y.val * X.val * C.val) ≤ (3 * (((k + 1 : ℕ) : ℝ)^2 + 2)) * D := by
    rw [← sqNorm_transpose (Y.val * X.val * C.val), transpose_mul, transpose_mul,
      C.property.1, Y.property.1, X.property.1]
    simpa only [C, Y, X, Matrix.mul_assoc] using h.private_block t b
  have he : (1 - C.val) * X.val * C.val =
      ((1 - C.val - Y.val) * X.val) * C.val + Y.val * X.val * C.val := by noncomm_ring
  change sqNorm ((1 - C.val) * X.val * C.val) ≤ _
  rw [he]
  have hadd := sqNorm_add_le (((1 - C.val - Y.val) * X.val) * C.val) (Y.val * X.val * C.val)
  linarith only [hadd, h1, h2]

/-- The non-filler answers cover the common anchor up to the local error. -/
theorem completeness [Fintype B] (h : Local color A P D) (t : Fin (k+1)) :
    sqNorm ((A t).val * (∑ b, (P t (color b).castSucc).val) - (A t).val) ≤
      (2 + 2 * ((k + 1 : ℕ) : ℝ)^2) * D := by
  let slot : B → Fin (k+1) := fun b => (color b).castSucc
  let filler (s : Fin (k+1)) := ¬ ∃ b, slot b = s
  let U := Finset.univ.filter filler
  let K := Finset.univ.filter fun s => ¬ filler s
  have hi : Function.Injective slot :=
    fun _ _ he => h.injective (Fin.castSucc_injective _ he)
  have himage : Finset.univ.image slot = K := by
    ext s
    simp only [K, filler, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  have hkeep : (∑ b, (P t (color b).castSucc).val) = ∑ s ∈ K, (P t s).val := by
    rw [← himage, Finset.sum_image hi.injOn]
  have hsplit : (∑ s ∈ U, (P t s).val) + (∑ s ∈ K, (P t s).val) = ∑ s, (P t s).val :=
    Finset.sum_filter_add_sum_filter_not Finset.univ filler (fun s => (P t s).val)
  have he : (A t).val * (∑ s ∈ K, (P t s).val) - (A t).val =
      (A t).val * ((∑ s, (P t s).val) - 1) - ∑ s ∈ U, (A t).val * (P t s).val := by
    rw [← hsplit]
    simp only [← Finset.mul_sum]
    noncomm_ring
  have h1 := (left_contract (A t) _).trans (h.copy_sum t)
  have h2 : sqNorm (∑ s ∈ U, (A t).val * (P t s).val) ≤ ((k + 1 : ℕ) : ℝ)^2 * D := by
    apply slot_sum _ _ h.nonneg
    intro s hs
    exact h.filler t s (Finset.mem_filter.mp hs).2
  rw [hkeep, he]
  have hsub := sqNorm_sub_le ((A t).val * ((∑ s, (P t s).val) - 1))
    (∑ s ∈ U, (A t).val * (P t s).val)
  linarith only [hsub, h1, h2]

end Local
end Networks.Packing
