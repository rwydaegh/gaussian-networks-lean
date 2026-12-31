import Capacity.Edges
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Networks.Gram
import Networks.MatrixPayLevel
import Networks.MatrixPayRank

/-! Quadratic trace bounds for the root copies, level transitions and payment maps. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix Capacity.Edge

namespace Networks.MatrixPay

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

private theorem star_projection {P : Mat} (hP : IsProjection P) : Pᴴ = P := by
  ext i j
  simpa only [conjTranspose_apply, star_trivial] using
    (show P j i = P i j from congrArg (fun M : Mat => M i j) hP.1)

private theorem sum_sq_le (S : ℕ) {a : ℝ} (ha : 0 ≤ a) (E : Fin S → Fin S → Mat)
    (herr : ∀ i j, ‖E i j‖ ≤ a) :
    ∑ i, ∑ j, ‖E i j‖ ^ 2 ≤ (S : ℝ) ^ 2 * a ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin S, ∑ _j : Fin S, a ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (sq_le_sq₀ (norm_nonneg _) ha).mpr (herr i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Copies with a common target projection, using a uniform Gram error. -/
theorem trace_le_add_copy_error (S : ℕ) (Q P : Mat) (Z : Fin S → Mat)
    (hQ : IsProjection Q) (hP : IsProjection P)
    (hPZ : ∀ i, P * Z i = Z i) (hZQ : ∀ i, Z i * Q = Z i)
    {a : ℝ} (ha : 0 ≤ a)
    (herr : ∀ i j, ‖(Z i)ᴴ * Z j - (if i = j then Q else 0)‖ ≤ a) :
    (S : ℝ) * Q.trace ≤ P.trace + (S : ℝ) ^ 2 * a ^ 2 := by
  have h := Gram.trace_le_add_gram_error P Q Z (star_projection hP) hP.2
    (star_projection hQ) hQ.2 hPZ hZQ
  rw [Fintype.card_fin] at h
  exact h.trans (add_le_add_right (sum_sq_le S ha _ herr) _)

/-- Each payment copy splits into two parts in the external sum of the receiving
spaces. The projection masses add, with no orthogonality requirement in the
original coordinate space. Norms and traces are unnormalized. -/
theorem trace_le_add_payment_error (S : ℕ) (Q G F : Mat) (A C : Fin S → Mat)
    (hQ : IsProjection Q) (hG : IsProjection G) (hF : IsProjection F)
    (hGA : ∀ i, G * A i = A i) (hFC : ∀ i, F * C i = C i)
    (hAQ : ∀ i, A i * Q = A i) (hCQ : ∀ i, C i * Q = C i)
    {a : ℝ} (ha : 0 ≤ a)
    (herr : ∀ i j, ‖(A i)ᴴ * A j + (C i)ᴴ * C j - (if i = j then Q else 0)‖ ≤ a) :
    (S : ℝ) * Q.trace ≤ G.trace + F.trace + (S : ℝ) ^ 2 * a ^ 2 := by
  let P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fromBlocks G 0 0 F
  let Z : Fin S → Matrix (Fin N ⊕ Fin N) (Fin N) ℝ := fun i => fromRows (A i) (C i)
  have hP : Pᴴ = P := by
    simp only [P, fromBlocks_conjTranspose, star_projection hG, star_projection hF,
      conjTranspose_zero]
  have hPP : P * P = P := by
    simp only [P, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, hG.2, hF.2]
  have hPZ (i : Fin S) : P * Z i = Z i := by
    simp only [P, Z, fromBlocks_mul_fromRows, zero_mul, add_zero, zero_add, hGA, hFC]
  have hZQ (i : Fin S) : Z i * Q = Z i := by
    simp only [Z, fromRows_mul, hAQ, hCQ]
  have htrace : P.trace = G.trace + F.trace := by
    simp only [P, trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
  have h := Gram.trace_le_add_gram_error P Q Z hP hPP (star_projection hQ) hQ.2 hPZ hZQ
  simp only [Fintype.card_fin, htrace, Z, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows] at h
  exact h.trans (add_le_add_right (sum_sq_le S ha _ herr) _)

/-- Four copies of the root corner fit into the full coordinate space up to
quadratic Gram error. -/
theorem root_rank_le (p : Mat) (Z : Fin 4 → Mat) (hp : IsProjection p)
    (hZp : ∀ i, Z i * p = Z i) {a : ℝ} (ha : 0 ≤ a)
    (herr : ∀ i j, ‖(Z i)ᴴ * Z j - (if i = j then p else 0)‖ ≤ a) :
    4 * p.trace ≤ (N : ℝ) + 16 * a ^ 2 := by
  have h1 : IsProjection (1 : Mat) := ⟨transpose_one, one_mul 1⟩
  have h := trace_le_add_copy_error 4 p 1 Z hp h1 (fun i => one_mul (Z i)) hZp ha herr
  norm_num [trace_one] at h
  exact h

/-- A compressed backwards shift bounds the next level by the current level
and a squared coisometry error. -/
theorem next_rank_le (P Q V : Mat) (hP : IsProjection P) (hQ : IsProjection Q)
    {a : ℝ} (ha : 0 ≤ a)
    (hV : ‖(P * Vᴴ * Q)ᴴ * (P * Vᴴ * Q) - Q‖ ≤ a) :
    Q.trace ≤ P.trace + a ^ 2 := by
  let Z : Fin 1 → Mat := fun _ => P * Vᴴ * Q
  have h := trace_le_add_copy_error 1 Q P Z hQ hP
    (fun _ => by simp only [Z, ← mul_assoc, hP.2])
    (fun _ => by simp only [Z, mul_assoc, hQ.2]) ha
    (fun i j => by simpa only [Z, Subsingleton.elim i j, ite_true] using hV)
  simpa using h

/-- On a halving step, the compressed backwards shift and the compressed
second embedding give two copies of the next level in the current level. -/
theorem halve_rank_le (P Q V U : Mat) (hP : IsProjection P) (hQ : IsProjection Q)
    {a : ℝ} (ha : 0 ≤ a)
    (hV : ‖(P * Vᴴ * Q)ᴴ * (P * Vᴴ * Q) - Q‖ ≤ a)
    (hU : ‖(P * U * Q)ᴴ * (P * U * Q) - Q‖ ≤ a)
    (hVU : ‖(P * Vᴴ * Q)ᴴ * (P * U * Q)‖ ≤ a) :
    2 * Q.trace ≤ P.trace + 4 * a ^ 2 := by
  let W := P * Vᴴ * Q
  let T := P * U * Q
  let Z : Fin 2 → Mat := ![W, T]
  have hZW (i : Fin 2) : P * Z i = Z i := by
    fin_cases i <;> simp [Z, W, T, ← mul_assoc, hP.2]
  have hZQ (i : Fin 2) : Z i * Q = Z i := by
    fin_cases i <;> simp [Z, W, T, mul_assoc, hQ.2]
  have hUV : ‖Tᴴ * W‖ ≤ a := by
    rw [← frobenius_norm_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    exact hVU
  have herr (i j : Fin 2) : ‖(Z i)ᴴ * Z j - (if i = j then Q else 0)‖ ≤ a := by
    fin_cases i <;> fin_cases j
    · simpa [Z, W] using hV
    · simpa [Z, W, T] using hVU
    · simpa [Z, W, T] using hUV
    · simpa [Z, T] using hU
  have h := trace_le_add_copy_error 2 Q P Z hQ hP hZW hZQ ha herr
  norm_num at h
  exact h

private theorem projection_mul_sq (P X : Mat) (hP : IsProjection P) :
    ‖P * X‖ ^ 2 = (Xᴴ * P * X).trace := by
  rw [Gram.frobenius_sq_eq_trace, conjTranspose_mul, star_projection hP]
  simp only [mul_assoc, ← mul_assoc P P X, hP.2]

private theorem projection_split_sq (P X : Mat) (hP : IsProjection P) :
    ‖X‖ ^ 2 = ‖(1 - P) * X‖ ^ 2 + ‖P * X‖ ^ 2 := by
  rw [projection_mul_sq _ _ (complement_projection _ hP), projection_mul_sq _ _ hP,
    Gram.frobenius_sq_eq_trace]
  simp only [mul_sub, mul_one, sub_mul, trace_sub]
  ring

/-- The trace of the distinguished root projection is controlled by its two
projection tests and the trace of the root compression. -/
theorem root_compression_le (p G R : Mat) (hp : IsProjection p) (hG : IsProjection G)
    (hR : IsProjection R) :
    R.trace ≤ (p * G * p).trace + ‖(1 - p) * R‖ ^ 2 + ‖(1 - G) * (p * R)‖ ^ 2 := by
  have htrace : ‖R‖ ^ 2 = R.trace := by
    rw [Gram.frobenius_sq_eq_trace, star_projection hR, hR.2]
  have hs := projection_split_sq p R hp
  have ht := projection_split_sq G (p * R) hG
  have hGP : ‖G * p‖ ^ 2 = (p * G * p).trace := by
    rw [projection_mul_sq G p hG, star_projection hp]
  have hcontract : ‖G * (p * R)‖ ^ 2 ≤ ‖G * p‖ ^ 2 := by
    rw [← mul_assoc, ← frobenius_norm_conjTranspose ((G * p) * R), conjTranspose_mul,
      star_projection hR, ← frobenius_norm_conjTranspose (G * p)]
    have hsplit := projection_split_sq R (G * p)ᴴ hR
    linarith [sq_nonneg ‖(1 - R) * (G * p)ᴴ‖]
  linarith

end Networks.MatrixPay
