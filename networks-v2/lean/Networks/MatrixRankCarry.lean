import Networks.MatrixRankGram

/-! Passing the fractional register from the next dyadic level. -/

noncomputable section

namespace Networks.MatrixRank

open Matrix Capacity.Edge Networks.MatrixClock
open scoped Matrix Matrix.Norms.Frobenius

variable {N : ℕ}

private theorem pair_projection {F : Mat N} (hF : IsProjection F) : IsProjection (fromBlocks F 0 0 F) := by
  constructor
  · simp only [fromBlocks_transpose, transpose_zero, hF.1]
  · simp only [fromBlocks_multiply, mul_zero, zero_mul, zero_add, add_zero, hF.2]

private theorem sandwich_change {A B D : Mat N} (hA : Contraction A)
    (hB : Contraction B) (hD : Contraction D) :
    ‖A * D * Aᵀ - B * D * Bᵀ‖ ≤ 2 * ‖A - B‖ := by
  have hf : A * D * Aᵀ - B * D * Bᵀ = (A - B) * (D * Aᵀ) + (B * D) * (Aᵀ - Bᵀ) := by
    noncomm_ring
  rw [hf, two_mul]
  have h := mul_left_le (hB.mul hD) (Aᵀ - Bᵀ)
  rw [← transpose_sub, frobenius_norm_transpose] at h
  exact (norm_add_le _ _).trans (add_le_add (mul_right_le (hD.mul hA.transpose) _) h)

private theorem cut_branch_close {P Q V W : Mat N} (hP : IsProjection P) (hQ : IsProjection Q)
    {e : ℝ} (hclose : ‖V - W‖ ≤ e) (hshift : ‖P * W - W * Q‖ ≤ e) :
    ‖P * V - P * W * Q‖ ≤ 2 * e := by
  have hf : P * V - P * W * Q = P * (V - W) + (P * W - W * Q) * (1 - Q) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_one, Matrix.mul_assoc, hQ.2]
    abel
  rw [hf, two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((mul_left_le (contraction_projection hP) _).trans hclose)
    ((mul_right_le (contraction_complement hQ) _).trans hshift))

private theorem carried_branch {P Q V W F G : Mat N}
    (hP : IsProjection P) (hQ : IsProjection Q) (hV : Contraction V) (hW : Contraction W)
    (hF : Contraction F) {e : ℝ}
    (hclose : ‖V - W‖ ≤ e) (hshift : ‖P * W - W * Q‖ ≤ e)
    (hG : ‖Q * F * Q - G‖ ≤ e) :
    ‖(P * W * Q) * G * (P * W * Q)ᵀ - (P * V) * F * (P * V)ᵀ‖ ≤ 5 * e := by
  let X := P * W * Q
  let Y := P * V
  have hX : Contraction X := ((contraction_projection hP).mul hW).mul (contraction_projection hQ)
  have hY : Contraction Y := (contraction_projection hP).mul hV
  have hXQ : X * Q = X := by simp only [X, Matrix.mul_assoc, hQ.2]
  have hQtX : Q * Xᵀ = Xᵀ := by
    simpa only [transpose_mul, hQ.1] using congrArg Matrix.transpose hXQ
  have hsubst : X * F * Xᵀ = X * (Q * F * Q) * Xᵀ := by
    calc
      _ = (X * Q) * F * (Q * Xᵀ) := by rw [hXQ, hQtX]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h₁ : ‖X * G * Xᵀ - X * F * Xᵀ‖ ≤ e := by
    rw [hsubst, ← sub_mul, ← mul_sub]
    have hG' : ‖G - Q * F * Q‖ ≤ e := by rwa [norm_sub_rev]
    exact ((mul_right_le hX.transpose _).trans (mul_left_le hX _)).trans hG'
  have hclose' : ‖X - Y‖ ≤ 2 * e := by
    rw [norm_sub_rev]
    exact cut_branch_close hP hQ hclose hshift
  have h₂ : ‖X * F * Xᵀ - Y * F * Yᵀ‖ ≤ 4 * e := by
    have h := sandwich_change hX hY hF
    linarith only [h, hclose']
  have h := (norm_sub_le_norm_sub_add_norm_sub (X * G * Xᵀ) (X * F * Xᵀ) (Y * F * Yᵀ)).trans
    (add_le_add h₁ h₂)
  exact h.trans_eq (by ring)

set_option maxHeartbeats 650000 in
/-- The two Gram matrices for carrying the fractional register from the next level. -/
theorem compressed_carry_grams (P Q V₀ V₁ W₀ W₁ F Ftail G Gtail : Mat N)
    (hP : IsProjection P) (hQ : IsProjection Q) (hG : IsProjection G) (hQG : Q * G = G)
    (hV₀ : Contraction V₀) (hV₁ : Contraction V₁) (hW₀ : Contraction W₀) (hW₁ : Contraction W₁)
    (hF : Contraction F) {e : ℝ}
    (hclose₀ : ‖V₀ - W₀‖ ≤ e) (hclose₁ : ‖V₁ - W₁‖ ≤ e)
    (hshift₀ : ‖P * W₀ - W₀ * Q‖ ≤ e) (hshift₁ : ‖P * W₁ - W₁ * Q‖ ≤ e)
    (hraw : ‖Ftail - (V₀ * F * V₀ᵀ + V₁ * F * V₁ᵀ)‖ ≤ e)
    (hFnext : ‖Q * F * Q - G‖ ≤ e) (hFtail : ‖P * Ftail * P - Gtail‖ ≤ e)
    (hsource : let M := fromCols (P * W₀ * Q) (P * W₁ * Q)
      ‖Mᴴ * M - fromBlocks Q 0 0 Q‖ ≤ e) :
    let M := fromCols (P * W₀ * Q) (P * W₁ * Q)
    let Y := M * fromBlocks G 0 0 G
    ‖Yᴴ * Y - fromBlocks G 0 0 G‖ ≤ e ∧ ‖Y * Yᴴ - Gtail‖ ≤ 12 * e := by
  let X₀ := P * W₀ * Q
  let X₁ := P * W₁ * Q
  let M := fromCols X₀ X₁
  let G₂ := fromBlocks G 0 0 G
  let Q₂ := fromBlocks Q 0 0 Q
  let Y := M * G₂
  have hQ₂G₂ : Q₂ * G₂ = G₂ := by
    simp only [Q₂, G₂, fromBlocks_multiply, mul_zero, zero_mul, zero_add, add_zero, hQG]
  have hsrc : ‖Yᴴ * Y - G₂‖ ≤ e :=
    (MatrixPay.clocks_compressed_source_gram M Q₂ G₂ (pair_projection hG) hQ₂G₂).trans hsource
  refine ⟨hsrc, ?_⟩
  have hY : Y * Yᴴ = X₀ * G * X₀ᵀ + X₁ * G * X₁ᵀ := by
    have h₁ : Y = fromCols (X₀ * G) (X₁ * G) := by
      simp only [Y, M, G₂, fromCols_mul_fromBlocks, mul_zero, zero_add, add_zero]
    rw [h₁, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, hG.1,
      Matrix.mul_assoc, ← Matrix.mul_assoc G G, hG.2]
  let C := (P * V₀) * F * (P * V₀)ᵀ + (P * V₁) * F * (P * V₁)ᵀ
  have hC : ‖Y * Yᴴ - C‖ ≤ 10 * e := by
    rw [hY, show X₀ * G * X₀ᵀ + X₁ * G * X₁ᵀ - C =
      (X₀ * G * X₀ᵀ - (P * V₀) * F * (P * V₀)ᵀ) +
        (X₁ * G * X₁ᵀ - (P * V₁) * F * (P * V₁)ᵀ) by unfold C; abel]
    have h₀ := carried_branch hP hQ hV₀ hW₀ hF hclose₀ hshift₀ hFnext
    have h₁ := carried_branch hP hQ hV₁ hW₁ hF hclose₁ hshift₁ hFnext
    exact (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))
  have hmid : ‖C - P * Ftail * P‖ ≤ e := by
    have hc : C - P * Ftail * P = P * ((V₀ * F * V₀ᵀ + V₁ * F * V₁ᵀ) - Ftail) * P := by
      simp only [C, transpose_mul, hP.1, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hc]
    exact ((mul_right_le (contraction_projection hP) _).trans (mul_left_le (contraction_projection hP) _)).trans
      (by rwa [norm_sub_rev])
  have h := (norm_sub_le_norm_sub_add_norm_sub (Y * Yᴴ) C Gtail).trans
    (add_le_add hC ((norm_sub_le_norm_sub_add_norm_sub C (P * Ftail * P) Gtail).trans
      (add_le_add hmid hFtail)))
  change ‖Y * Yᴴ - Gtail‖ ≤ _
  linarith only [h]

end Networks.MatrixRank
