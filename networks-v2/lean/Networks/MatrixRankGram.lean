import Networks.MatrixRankRows
import Networks.MatrixClockLevels
import Networks.MatrixPayRank

/-! Frobenius bounds for the rank maps after compression. -/

noncomputable section

namespace Networks.MatrixRank

open Matrix Capacity.Edge Networks.MatrixClock
open scoped Matrix Matrix.Norms.Frobenius

variable {N : ℕ}

private theorem trace_blocks (A B C D : Mat N) : (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp only [trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

private theorem frobenius_sq_blocks (A B C D : Mat N) :
    ‖fromBlocks A B C D‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + ‖D‖ ^ 2 := by
  rw [Gram.frobenius_sq_eq_trace, fromBlocks_conjTranspose, fromBlocks_multiply, trace_blocks]
  simp only [trace_add, ← Gram.frobenius_sq_eq_trace]
  ring

/-- The four blocks contribute their squared norms to the rectangular Gram row. -/
theorem norm_le_two_of_blocks (Z : DoubleMat N) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ s t, ‖blockAt Z s t‖ ≤ a) : ‖Z‖ ≤ 2 * a := by
  have hz : fromBlocks (blockAt Z 0 0) (blockAt Z 0 1) (blockAt Z 1 0) (blockAt Z 1 1) = Z := by
    ext (i | i) (j | j) <;> rfl
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  conv_lhs => rw [← hz, frobenius_sq_blocks]
  have hs s t := (sq_le_sq₀ (norm_nonneg _) ha).mpr (h s t)
  nlinarith only [hs 0 0, hs 0 1, hs 1 0, hs 1 1]

def squareMap (A : Fin 2 → Fin 2 → Mat N) : DoubleMat N :=
  fromBlocks (A 0 0) (A 0 1) (A 1 0) (A 1 1)

/-- Source Gram block expressed in terms of the two rows of the map. -/
theorem source_block (A : Fin 2 → Fin 2 → Mat N) (F : Mat N) (i j : Fin 2) :
    blockAt ((squareMap A)ᴴ * squareMap A - fromBlocks F 0 0 F) i j =
      (A 0 i)ᵀ * A 0 j + (A 1 i)ᵀ * A 1 j - (if i = j then F else 0) := by
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [blockAt, blockIndex, squareMap, fromBlocks_transpose, fromBlocks_multiply]

/-- Range Gram block expressed in terms of the two columns of the map. -/
theorem range_block (A : Fin 2 → Fin 2 → Mat N) (F T : Mat N) (i j : Fin 2) :
    blockAt (squareMap A * (squareMap A)ᴴ - fromBlocks T 0 0 F) i j =
      A i 0 * (A j 0)ᵀ + A i 1 * (A j 1)ᵀ - (if i = j then if i = 0 then T else F else 0) := by
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [blockAt, blockIndex, squareMap, fromBlocks_transpose, fromBlocks_multiply]

private theorem compress_sources {P A B C D F F' : Mat N}
    (hP : IsProjection P) (hA : Contraction A) (hC : Contraction C) {e : ℝ}
    (hB : ‖P * B - B * P‖ ≤ e) (hD : ‖P * D - D * P‖ ≤ e)
    (hraw : ‖Aᵀ * B + Cᵀ * D - F‖ ≤ e) (hF : ‖P * F * P - F'‖ ≤ e) :
    ‖(P * A * P)ᵀ * (P * B * P) + (P * C * P)ᵀ * (P * D * P) - F'‖ ≤ 4 * e := by
  let E₁ := (P * A * P)ᵀ * (P * B * P) - P * (Aᵀ * B) * P
  let E₂ := (P * C * P)ᵀ * (P * D * P) - P * (Cᵀ * D) * P
  have he₁ : ‖E₁‖ ≤ e := (source_gram_compression hP hP hA).trans hB
  have he₂ : ‖E₂‖ ≤ e := (source_gram_compression hP hP hC).trans hD
  have hf : ‖P * (Aᵀ * B + Cᵀ * D - F) * P‖ ≤ e :=
    ((mul_right_le (contraction_projection hP) _).trans
      (mul_left_le (contraction_projection hP) _)).trans hraw
  have hform : (P * A * P)ᵀ * (P * B * P) + (P * C * P)ᵀ * (P * D * P) - F' =
      E₁ + E₂ + P * (Aᵀ * B + Cᵀ * D - F) * P + (P * F * P - F') := by
    simp only [E₁, E₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    abel
  rw [hform]
  have h := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add he₁ he₂)) hf)) hF)
  linarith only [h]

set_option maxHeartbeats 650000 in
/-- A compressed rank split has source and range Gram error at most eight
uniform ambient, locality and rounding errors. -/
theorem compressed_split_grams (P : Mat N) (A : Fin 2 → Fin 2 → Mat N)
    (F₀ F₁ T G₀ G₁ U : Mat N) (hP : IsProjection P) (hA : ∀ s t, Contraction (A s t))
    {e : ℝ} (he : 0 ≤ e)
    (hloc : ∀ s t, ‖P * A s t - A s t * P‖ ≤ e)
    (hsource : ∀ s t, ‖blockAt ((squareMap A)ᴴ * squareMap A - fromBlocks F₀ 0 0 F₀) s t‖ ≤ e)
    (hrange : ∀ s t, ‖blockAt (squareMap A * (squareMap A)ᴴ - fromBlocks T 0 0 F₁) s t‖ ≤ e)
    (hF₀ : ‖P * F₀ * P - G₀‖ ≤ e) (hF₁ : ‖P * F₁ * P - G₁‖ ≤ e)
    (hT : ‖P * T * P - U‖ ≤ e) :
    let X := squareMap (fun s t => P * A s t * P)
    ‖Xᴴ * X - fromBlocks G₀ 0 0 G₀‖ ≤ 8 * e ∧ ‖X * Xᴴ - fromBlocks U 0 0 G₁‖ ≤ 8 * e := by
  let X := fun s t => P * A s t * P
  constructor
  · have hb s t : ‖blockAt ((squareMap X)ᴴ * squareMap X - fromBlocks G₀ 0 0 G₀) s t‖ ≤ 4 * e := by
      rw [source_block]
      have hf : ‖P * (if s = t then F₀ else 0) * P - (if s = t then G₀ else 0)‖ ≤ e := by
        by_cases h : s = t
        · simpa only [h, ite_true] using hF₀
        · simpa only [h, ite_false, mul_zero, zero_mul, sub_zero, norm_zero] using he
      simpa only [X] using compress_sources hP (hA 0 s) (hA 1 s) (hloc 0 t) (hloc 1 t)
        (by simpa only [source_block] using hsource s t) hf
    exact (norm_le_two_of_blocks _ (by positivity) hb).trans_eq (by ring)
  · have hloc' s t : ‖P * (A s t)ᵀ - (A s t)ᵀ * P‖ ≤ e := by
      rw [← frobenius_norm_transpose, transpose_sub, transpose_mul, transpose_mul,
        hP.1, transpose_transpose, norm_sub_rev]
      exact hloc s t
    have hb s t : ‖blockAt (squareMap X * (squareMap X)ᴴ - fromBlocks U 0 0 G₁) s t‖ ≤ 4 * e := by
      rw [range_block]
      have hf : ‖P * (if s = t then if s = 0 then T else F₁ else 0) * P -
          (if s = t then if s = 0 then U else G₁ else 0)‖ ≤ e := by
        by_cases h : s = t
        · subst t
          by_cases h₀ : s = 0
          · simpa only [h₀, ite_true] using hT
          · simpa only [h₀, ite_true, ite_false] using hF₁
        · simpa only [h, ite_false, mul_zero, zero_mul, sub_zero, norm_zero] using he
      simpa only [X, transpose_mul, hP.1, transpose_transpose, Matrix.mul_assoc] using
        compress_sources hP (hA s 0).transpose (hA s 1).transpose (hloc' t 0) (hloc' t 1)
          (by simpa only [range_block, transpose_transpose] using hrange s t) hf
    exact (norm_le_two_of_blocks _ (by positivity) hb).trans_eq (by ring)

end Networks.MatrixRank
