import Capacity.Edges
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Ring
import Networks.Gram
import Networks.MatrixRect

/-! Quadratic rank recursions for the bit registers of the polynomial clock. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix Capacity.Edge

namespace Networks.MatrixPay

/-- Combining the doubling recursions for the successive bits multiplies the
uniform trace error by the sum of the place weights. -/
theorem dyadic_trace_error (k : ℕ) (f t : ℕ → ℝ) {a : ℝ}
    (hstep : ∀ r < k, |2 * f r - t r - f (r + 1)| ≤ a) :
    |(2 : ℝ) ^ k * f 0 - (∑ r ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - r) * t r) - f k| ≤
      ((2 : ℝ) ^ k - 1) * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : (∑ r ∈ Finset.range (k + 1), (2 : ℝ) ^ (k + 1 - 1 - r) * t r) =
        2 * (∑ r ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - r) * t r) + t k := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro r hr
        have hrk := Finset.mem_range.mp hr
        have hexp : k + 1 - 1 - r = (k - 1 - r) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      · simp
    let residual := (2 : ℝ) ^ k * f 0 -
      (∑ r ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - r) * t r) - f k
    have hlower : |residual| ≤ ((2 : ℝ) ^ k - 1) * a :=
      ih (fun r hr => hstep r (Nat.lt.step hr))
    have hsplit : (2 : ℝ) ^ (k + 1) * f 0 -
        (∑ r ∈ Finset.range (k + 1), (2 : ℝ) ^ (k + 1 - 1 - r) * t r) - f (k + 1) =
        2 * residual + (2 * f k - t k - f (k + 1)) := by
      rw [hsum, pow_succ]
      dsimp [residual]
      ring
    rw [hsplit]
    calc
      _ ≤ |2 * residual| + |2 * f k - t k - f (k + 1)| := abs_add_le _ _
      _ ≤ 2 * (((2 : ℝ) ^ k - 1) * a) + a := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ))]
        exact add_le_add (mul_le_mul_of_nonneg_left hlower (by positivity))
          (hstep k (Nat.lt_succ_self k))
      _ = _ := by rw [pow_succ]; ring

private theorem fromBlocks_projection {n : Type*} [Fintype n] {P Q : Matrix n n ℝ}
    (hP : IsProjection P) (hQ : IsProjection Q) : IsProjection (fromBlocks P 0 0 Q) := by
  constructor
  · simp only [fromBlocks_transpose, transpose_zero, hP.1, hQ.1]
  · simp only [fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, hP.2, hQ.2]

private theorem fromBlocks_trace {n : Type*} [Fintype n] (P Q : Matrix n n ℝ) :
    (fromBlocks P 0 0 Q).trace = P.trace + Q.trace := by
  simp only [trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ
local notation "DoubleMat" => Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ

private theorem uniform_gram_rank_error {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ)
    (P : Matrix n n ℝ) (Q : Matrix m m ℝ) (hP : IsProjection P) (hQ : IsProjection Q)
    {a : ℝ} (ha : 0 ≤ a) (hsource : ‖Bᴴ * B - P‖ ≤ a) (htarget : ‖B * Bᴴ - Q‖ ≤ a) :
    |P.trace - Q.trace| ≤ 4 * a ^ 2 := by
  have hgram := MatrixRect.gram_bound B P Q hP hQ
  have hsp := (sq_le_sq₀ (norm_nonneg _) ha).2 hsource
  have htp := (sq_le_sq₀ (norm_nonneg _) ha).2 htarget
  linarith

/-- The row of two root maps compares the distinguished rank to twice the
rank of the first fractional register. -/
theorem clocks_root_rank (B : Matrix (Fin N) (Fin N ⊕ Fin N) ℝ) (F R : Mat)
    (hF : IsProjection F) (hR : IsProjection R) {a : ℝ} (ha : 0 ≤ a)
    (hsource : ‖Bᴴ * B - fromBlocks F 0 0 F‖ ≤ a) (htarget : ‖B * Bᴴ - R‖ ≤ a) :
    |R.trace - 2 * F.trace| ≤ 4 * a ^ 2 := by
  have h := uniform_gram_rank_error B (fromBlocks F 0 0 F) R (fromBlocks_projection hF hF) hR
    ha hsource htarget
  rw [fromBlocks_trace, ← two_mul, abs_sub_comm] at h
  exact h

/-- The level row has two copies of the complement of the root as its
source and the full space as its target. -/
theorem clocks_root_level_rank (B : Matrix (Fin N) (Fin N ⊕ Fin N) ℝ) (Q : Mat)
    (hQ : IsProjection Q) {a : ℝ} (ha : 0 ≤ a)
    (hsource : ‖Bᴴ * B - fromBlocks (1 - Q) 0 0 (1 - Q)‖ ≤ a)
    (htarget : ‖B * Bᴴ - 1‖ ≤ a) :
    |2 * Q.trace - (N : ℝ)| ≤ 4 * a ^ 2 := by
  have h1 : IsProjection (1 : Mat) := ⟨transpose_one, one_mul 1⟩
  have h := clocks_root_rank B (1 - Q) 1 (complement_projection Q hQ) h1 ha hsource htarget
  simp only [trace_sub, trace_one, Fintype.card_fin] at h
  rwa [show (N : ℝ) - 2 * ((N : ℝ) - Q.trace) = 2 * Q.trace - (N : ℝ) by ring] at h

/-- Compressing the source Gram matrix of the level map to a fractional
register does not increase its error. -/
theorem clocks_compressed_source_gram {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (E P : Matrix n n ℝ)
    (hP : IsProjection P) (hEP : E * P = P) :
    ‖(M * P)ᴴ * (M * P) - P‖ ≤ ‖Mᴴ * M - E‖ := by
  have hstar : Pᴴ = P := by simpa using hP.1
  have hpsd : (1 - Pᴴ * P).PosSemidef := by
    have H := posSemidef_conjTranspose_mul_self (1 - P)
    convert H using 1
    simp only [conjTranspose_sub, conjTranspose_one, hstar, sub_mul, mul_sub,
      one_mul, mul_one, hP.2]
    abel
  have hform : (M * P)ᴴ * (M * P) - P = P * (Mᴴ * M - E) * P := by
    simp only [conjTranspose_mul, hstar, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      hEP, hP.2]
  rw [hform, ← frobenius_norm_conjTranspose, conjTranspose_mul, hstar]
  exact (Gram.frobenius_mul_left_le _ _ hpsd).trans
    ((frobenius_norm_conjTranspose _).le.trans (Gram.frobenius_mul_left_le _ _ hpsd))

/-- The two Gram matrices of the bit map encode a single doubling step. -/
theorem clocks_bit_rank (B : DoubleMat) (F T F' : Mat)
    (hF : IsProjection F) (hT : IsProjection T) (hF' : IsProjection F')
    {a : ℝ} (ha : 0 ≤ a)
    (hsource : ‖Bᴴ * B - fromBlocks F 0 0 F‖ ≤ a)
    (htarget : ‖B * Bᴴ - fromBlocks T 0 0 F'‖ ≤ a) :
    |2 * F.trace - T.trace - F'.trace| ≤ 4 * a ^ 2 := by
  have h := uniform_gram_rank_error B (fromBlocks F 0 0 F) (fromBlocks T 0 0 F')
    (fromBlocks_projection hF hF) (fromBlocks_projection hT hF')
    ha hsource htarget
  simpa only [fromBlocks_trace, ← two_mul, sub_add_eq_sub_sub] using h

/-- A complete digit and the transport of the remaining fraction across two
copies of the next level. Norms and traces are unnormalized. -/
theorem clocks_digit_rank (k : ℕ) (F T : ℕ → Mat) (Fnext : Mat)
    (B : ℕ → DoubleMat) (Y : Matrix (Fin N) (Fin N ⊕ Fin N) ℝ)
    (hF : ∀ r ≤ k, IsProjection (F r)) (hT : ∀ r < k, IsProjection (T r))
    (hFnext : IsProjection Fnext) {a : ℝ} (ha : 0 ≤ a)
    (hsource : ∀ r < k, ‖(B r)ᴴ * B r - fromBlocks (F r) 0 0 (F r)‖ ≤ a)
    (htarget : ∀ r < k, ‖B r * (B r)ᴴ - fromBlocks (T r) 0 0 (F (r + 1))‖ ≤ a)
    (hYsource : ‖Yᴴ * Y - fromBlocks Fnext 0 0 Fnext‖ ≤ a)
    (hYtarget : ‖Y * Yᴴ - F k‖ ≤ a) :
    |(2 : ℝ) ^ k * (F 0).trace -
      (∑ r ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - r) * (T r).trace) - 2 * Fnext.trace| ≤
      4 * (2 : ℝ) ^ k * a ^ 2 := by
  have hstep (r : ℕ) (hr : r < k) := clocks_bit_rank (B r) (F r) (T r) (F (r + 1))
    (hF r hr.le) (hT r hr) (hF (r + 1) hr) ha (hsource r hr) (htarget r hr)
  have hdigit := dyadic_trace_error k (fun r => (F r).trace) (fun r => (T r).trace) hstep
  have htransport := clocks_root_rank Y Fnext (F k) hFnext (hF k le_rfl) ha hYsource hYtarget
  let total := (2 : ℝ) ^ k * (F 0).trace -
    (∑ r ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - r) * (T r).trace)
  change |total - (F k).trace| ≤ _ at hdigit
  change |total - 2 * Fnext.trace| ≤ _
  rw [show total - 2 * Fnext.trace = (total - (F k).trace) + ((F k).trace - 2 * Fnext.trace) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hdigit htransport).trans_eq (by ring))

end

end Networks.MatrixPay
