import Networks.MatrixClockLevels
import Networks.MatrixPayRank

/-! Quadratic comparison of adjacent clock levels by the two compressed shifts. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix Capacity.Edge Networks.MatrixClock

namespace Networks.MatrixPay

variable {N : ℕ}

private theorem trace_blocks (A B C D : Mat N) : (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp only [trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

private theorem frobenius_sq_blocks (A B C D : Mat N) :
    ‖fromBlocks A B C D‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + ‖D‖ ^ 2 := by
  rw [Gram.frobenius_sq_eq_trace, fromBlocks_conjTranspose, fromBlocks_multiply, trace_blocks]
  simp only [trace_add, ← Gram.frobenius_sq_eq_trace]
  ring

private theorem blocks_sub (A B C D A' B' C' D' : Mat N) :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

private theorem source_block_error {P Q X Y : Mat N}
    (hP : IsProjection P) (hQ : IsProjection Q) (hX : Contraction X) :
    ‖(P * X * Q)ᴴ * (P * Y * Q) - (X * Q)ᴴ * (Y * Q)‖ ≤ ‖P * Y - Y * Q‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_mul, hQ.1, mul_assoc] using
    source_gram_compression (Y := Y) hP hQ hX

private theorem diagonal_pair_projection {P : Mat N} (hP : IsProjection P) :
    IsProjection (fromBlocks P 0 0 P) := by
  constructor
  · simp only [fromBlocks_transpose, transpose_zero, hP.1]
  · simp only [fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, hP.2]

set_option maxHeartbeats 600000 in
/-- Compressing the two branches to a pair of adjacent levels increases
both Gram defects by at most twice the uniform branch intertwining defect. -/
theorem compressed_level_gram (P Q S V₀ V₁ : Mat N)
    (hP : IsProjection P) (hQ : IsProjection Q) (hSQ : S * Q = Q)
    (hV₀ : Contraction V₀) (hV₁ : Contraction V₁) {a : ℝ} (ha : 0 ≤ a)
    (h₀ : ‖P * V₀ - V₀ * Q‖ ≤ a) (h₁ : ‖P * V₁ - V₁ * Q‖ ≤ a) :
    let V := fromCols V₀ V₁
    let M := fromCols (P * V₀ * Q) (P * V₁ * Q)
    ‖Mᴴ * M - fromBlocks Q 0 0 Q‖ ≤ ‖Vᴴ * V - fromBlocks S 0 0 S‖ + 2 * a ∧
      ‖M * Mᴴ - P‖ ≤ ‖V * Vᴴ - 1‖ + 2 * a := by
  let V := fromCols V₀ V₁
  let M := fromCols (P * V₀ * Q) (P * V₁ * Q)
  let W := fromCols (V₀ * Q) (V₁ * Q)
  let Q₂ := fromBlocks Q 0 0 Q
  let S₂ := fromBlocks S 0 0 S
  change ‖Mᴴ * M - Q₂‖ ≤ ‖Vᴴ * V - S₂‖ + 2 * a ∧ ‖M * Mᴴ - P‖ ≤ ‖V * Vᴴ - 1‖ + 2 * a
  have hsource : ‖Wᴴ * W - Q₂‖ ≤ ‖Vᴴ * V - S₂‖ := by
    have hW : W = V * Q₂ := by
      simp only [W, V, Q₂, fromCols_mul_fromBlocks, mul_zero, add_zero, zero_add]
    have hSQ₂ : S₂ * Q₂ = Q₂ := by
      simp only [S₂, Q₂, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, hSQ]
    rw [hW]
    exact clocks_compressed_source_gram V S₂ Q₂ (diagonal_pair_projection hQ) hSQ₂
  have hlocal : ‖Mᴴ * M - Wᴴ * W‖ ≤ 2 * a := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) ha)).mp
    simp only [M, W, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      blocks_sub, frobenius_sq_blocks]
    have h (X Y : Mat N) (hX : Contraction X) (hY : ‖P * Y - Y * Q‖ ≤ a) :=
      (sq_le_sq₀ (norm_nonneg _) ha).mpr ((source_block_error hP hQ hX).trans hY)
    nlinarith only [h V₀ V₀ hV₀ h₀, h V₀ V₁ hV₀ h₁, h V₁ V₀ hV₁ h₀, h V₁ V₁ hV₁ h₁]
  constructor
  · rw [show Mᴴ * M - Q₂ = (Mᴴ * M - Wᴴ * W) + (Wᴴ * W - Q₂) by abel, add_comm]
    exact (norm_add_le _ _).trans (add_le_add hsource hlocal)
  · let X : Fin 2 → Mat N := ![V₀, V₁]
    have hX (i : Fin 2) : Contraction (X i) := by
      fin_cases i
      · exact hV₀
      · exact hV₁
    have h := range_gram_compression_sum X hP hQ hX
    simp only [Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hMrange : M * Mᴴ = (P * V₀ * Q) * (P * V₀ * Q)ᵀ + (P * V₁ * Q) * (P * V₁ * Q)ᵀ := by
      dsimp only [M]
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
      simp only [conjTranspose_eq_transpose_of_trivial]
    have hVrange : V * Vᴴ = V₀ * V₀ᵀ + V₁ * V₁ᵀ := by
      dsimp only [V]
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
      simp only [conjTranspose_eq_transpose_of_trivial]
    rw [hMrange, hVrange]
    refine h.trans ?_
    linarith only [h₀, h₁]

private theorem next_level_in_complement (a : Fin N → ℝ) (l : ℕ) :
    (1 - spectralIndicator a 1) * spectralIndicator a (dyadic (l + 1)) =
      spectralIndicator a (dyadic (l + 1)) := by
  have hne : dyadic (l + 1) ≠ 1 := by
    rw [dyadic_succ]
    linarith [dyadic_le_one l]
  rw [sub_mul, one_mul, sub_eq_self, spectralIndicator, spectralIndicator, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases h : a i = dyadic (l + 1)
    · simp [h, hne]
    · simp [h]
  · simp [hij]

/-- The two Gram row errors on the rounded clock are controlled by the original
row errors and the dyadic separation of adjacent levels. -/
theorem dyadic_level_gram (a : Fin N → ℝ) (ha : ∀ i, a i ∈ dyadicSpectrum)
    (V₀ V₁ : Mat N) (l : ℕ) (hV₀ : Contraction V₀) (hV₁ : Contraction V₁)
    {δ e : ℝ} (he : 0 ≤ e)
    (h₀ : ‖diagonal a * V₀ - (2 : ℝ) • (V₀ * diagonal a)‖ ≤ e)
    (h₁ : ‖diagonal a * V₁ - (2 : ℝ) • (V₁ * diagonal a)‖ ≤ e)
    (hsource : let V := fromCols V₀ V₁
      let S := (1 : Mat N) - spectralIndicator a 1
      ‖Vᴴ * V - fromBlocks S 0 0 S‖ ≤ δ)
    (hrange : let V := fromCols V₀ V₁; ‖V * Vᴴ - 1‖ ≤ δ) :
    let P := spectralIndicator a (dyadic l)
    let Q := spectralIndicator a (dyadic (l + 1))
    let M := fromCols (P * V₀ * Q) (P * V₁ * Q)
    ‖Mᴴ * M - fromBlocks Q 0 0 Q‖ ≤ δ + (2 : ℝ) ^ (l + 2) * e ∧
      ‖M * Mᴴ - P‖ ≤ δ + (2 : ℝ) ^ (l + 2) * e := by
  let P := spectralIndicator a (dyadic l)
  let Q := spectralIndicator a (dyadic (l + 1))
  let S := (1 : Mat N) - spectralIndicator a 1
  let V := fromCols V₀ V₁
  let η := (2 : ℝ) ^ (l + 1) * e
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hshift (X : Mat N) (hX : ‖diagonal a * X - (2 : ℝ) • (X * diagonal a)‖ ≤ e) :
      ‖P * X - X * Q‖ ≤ η :=
    (dyadic_shift a ha X l).trans (mul_le_mul_of_nonneg_left hX (by positivity))
  have h := compressed_level_gram P Q S V₀ V₁
    (spectralIndicator_projection _ _) (spectralIndicator_projection _ _)
    (next_level_in_complement _ _) hV₀ hV₁ hη (hshift V₀ h₀) (hshift V₁ h₁)
  have hpow : 2 * η = (2 : ℝ) ^ (l + 2) * e := by
    dsimp [η]
    rw [show l + 2 = (l + 1) + 1 by rfl, pow_succ]
    ring
  exact ⟨h.1.trans (by rw [hpow]; exact add_le_add_left hsource _),
    h.2.trans (by rw [hpow]; exact add_le_add_left hrange _)⟩

/-- The next nonzero dyadic level pays twice its trace into the current level,
with quadratic error in the original Gram and rounded-clock shift defects. -/
theorem dyadic_level_rank (a : Fin N → ℝ) (ha : ∀ i, a i ∈ dyadicSpectrum)
    (V₀ V₁ : Mat N) (l : ℕ) (hV₀ : Contraction V₀) (hV₁ : Contraction V₁)
    {δ e : ℝ} (he : 0 ≤ e)
    (h₀ : ‖diagonal a * V₀ - (2 : ℝ) • (V₀ * diagonal a)‖ ≤ e)
    (h₁ : ‖diagonal a * V₁ - (2 : ℝ) • (V₁ * diagonal a)‖ ≤ e)
    (hsource : let V := fromCols V₀ V₁
      let S := (1 : Mat N) - spectralIndicator a 1
      ‖Vᴴ * V - fromBlocks S 0 0 S‖ ≤ δ)
    (hrange : let V := fromCols V₀ V₁; ‖V * Vᴴ - 1‖ ≤ δ) :
    |2 * (spectralIndicator a (dyadic (l + 1))).trace -
      (spectralIndicator a (dyadic l)).trace| ≤ 4 * (δ + (2 : ℝ) ^ (l + 2) * e) ^ 2 := by
  let P := spectralIndicator a (dyadic l)
  let Q := spectralIndicator a (dyadic (l + 1))
  let M := fromCols (P * V₀ * Q) (P * V₁ * Q)
  have h := dyadic_level_gram a ha V₀ V₁ l hV₀ hV₁ he h₀ h₁ hsource hrange
  have hnonneg : 0 ≤ δ + (2 : ℝ) ^ (l + 2) * e := (norm_nonneg _).trans h.1
  rw [abs_sub_comm]
  exact clocks_root_rank M Q P (spectralIndicator_projection _ _) (spectralIndicator_projection _ _)
    hnonneg h.1 h.2

/-- Starting with the diagonalized clock before rounding, choose all the dyadic
levels together. A single bound on the four original row defects controls
both level Gram errors and their quadratic rank comparison at every depth. -/
theorem exists_dyadic_level_ranks (a : Fin N → ℝ) (V₀ V₁ : Mat N)
    (ha : ∀ i, a i = 1 ∨ a i ≤ 1 / 2) (hV₀ : Contraction V₀) (hV₁ : Contraction V₁)
    (hiso : V₀ᵀ * V₀ = 1 - spectralIndicator a 1)
    (hsupport : V₀ * (1 - spectralIndicator a 1) = V₀)
    {δ : ℝ}
    (h₀ : ‖diagonal a * V₀ - (2 : ℝ) • (V₀ * diagonal a)‖ ≤ δ)
    (h₁ : ‖diagonal a * V₁ - (2 : ℝ) • (V₁ * diagonal a)‖ ≤ δ)
    (hsource : let V := fromCols V₀ V₁
      let S := (1 : Mat N) - spectralIndicator a 1
      ‖Vᴴ * V - fromBlocks S 0 0 S‖ ≤ δ)
    (hrange : let V := fromCols V₀ V₁; ‖V * Vᴴ - 1‖ ≤ δ) :
    ∃ b : Fin N → ℝ, (∀ i, b i ∈ dyadicSpectrum) ∧ (∀ i, a i = 1 ↔ b i = 1) ∧
      ‖diagonal a - diagonal b‖ ≤ δ ∧
      ∀ l : ℕ,
        let P := spectralIndicator b (dyadic l)
        let Q := spectralIndicator b (dyadic (l + 1))
        let M := fromCols (P * V₀ * Q) (P * V₁ * Q)
        let η := (1 + (2 : ℝ) ^ (l + 4)) * δ
        ‖Mᴴ * M - fromBlocks Q 0 0 Q‖ ≤ η ∧ ‖M * Mᴴ - P‖ ≤ η ∧
          |2 * Q.trace - P.trace| ≤ 4 * η ^ 2 := by
  obtain ⟨b, hb, hsame, hround⟩ := exists_dyadic_rounding a V₀ ha hV₀ hiso hsupport
  have hD : diagonal (fun i => 2 * a i) = (2 : ℝ) • diagonal a := by
    rw [← diagonal_smul]
    rfl
  rw [hD, mul_smul_comm] at hround
  have hroundδ : ‖diagonal a - diagonal b‖ ≤ δ := hround.trans h₀
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h₀
  have hroot : spectralIndicator a 1 = spectralIndicator b 1 := by
    unfold spectralIndicator
    congr 1
    funext i
    simp only [hsame i]
  have hsource' : let V := fromCols V₀ V₁
      let S := (1 : Mat N) - spectralIndicator b 1
      ‖Vᴴ * V - fromBlocks S 0 0 S‖ ≤ δ := by
    simpa only [← hroot] using hsource
  have hroundShift (X : Mat N) (hX : Contraction X)
      (hXδ : ‖diagonal a * X - (2 : ℝ) • (X * diagonal a)‖ ≤ δ) :
      ‖diagonal b * X - (2 : ℝ) • (X * diagonal b)‖ ≤ 4 * δ := by
    refine (intertwine_perturbation (A := diagonal a) (B := diagonal b) hX 2).trans ?_
    have hrev : ‖diagonal b - diagonal a‖ ≤ δ := by rwa [norm_sub_rev]
    have hmul := mul_le_mul_of_nonneg_left hrev (by norm_num : (0 : ℝ) ≤ 1 + |2|)
    norm_num at hmul ⊢
    linarith
  refine ⟨b, hb, hsame, hroundδ, fun l => ?_⟩
  have he : 0 ≤ 4 * δ := by positivity
  have hη : δ + (2 : ℝ) ^ (l + 2) * (4 * δ) = (1 + (2 : ℝ) ^ (l + 4)) * δ := by
    rw [show l + 4 = (l + 2) + 2 by rfl, pow_add]
    ring
  have hgram := dyadic_level_gram b hb V₀ V₁ l hV₀ hV₁ he
    (hroundShift V₀ hV₀ h₀) (hroundShift V₁ hV₁ h₁) hsource' hrange
  have hrank := dyadic_level_rank b hb V₀ V₁ l hV₀ hV₁ he
    (hroundShift V₀ hV₀ h₀) (hroundShift V₁ hV₁ h₁) hsource' hrange
  exact ⟨hgram.1.trans_eq hη, hgram.2.trans_eq hη, by simpa only [hη] using hrank⟩

end Networks.MatrixPay
