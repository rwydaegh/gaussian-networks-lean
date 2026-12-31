import Capacity.Gaussian
import Networks.LupinMatrix

/-! Determinant comparisons for a real Gaussian network cut. -/

noncomputable section

namespace Networks.CutUpper

open Matrix
open scoped MatrixOrder

variable {m n : ℕ}

private theorem cut_psd (B : Matrix (Fin n) (Fin m) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef) :
    (B * K * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hK.mul_mul_conjTranspose_same B

private theorem gram_psd (B : Matrix (Fin n) (Fin m) ℝ) :
    (B * Bᵀ).PosSemidef := by
  simpa only [Matrix.mul_one] using cut_psd B PosSemidef.one

private theorem det_le_add_psd {A D : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) : A.det ≤ (A + D).det := by
  have hAD := hA.add_posSemidef hD
  let R := CFC.sqrt D
  have hR : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).1.eq
  have hRR : R * R = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hfactor := det_add_mul R R (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  rw [hRR] at hfactor
  rw [hfactor]
  have h := hA.inv.posSemidef.conjTranspose_mul_mul_same R
  rw [hR] at h
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (Capacity.Channel.det_noise_ge_one h) hA.det_pos.le

/-- The matrix induced on the inputs by the inverse of the output covariance
with independent inputs is bounded above by the identity. -/
theorem crossing_contraction (B : Matrix (Fin n) (Fin m) ℝ) :
    (1 - Bᵀ * (1 + B * Bᵀ)⁻¹ * B).PosSemidef := by
  let A := 1 + B * Bᵀ
  have hA : A.PosDef := PosDef.one.add_posSemidef (gram_psd B)
  let inst : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hI : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := PosDef.one
  let instOne : Invertible (1 : Matrix (Fin m) (Fin m) ℝ) := invertibleOne
  have hblock : (fromBlocks A B Bᴴ 1).PosSemidef := by
    apply (PosDef.fromBlocks₂₂ A B hI).mpr
    simpa only [A, inv_one, Matrix.mul_one, conjTranspose_eq_transpose_of_trivial,
      add_sub_cancel_right] using (PosSemidef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
  simpa only [A, conjTranspose_eq_transpose_of_trivial] using
    (PosDef.fromBlocks₁₁ B 1 hA).mp hblock

/-- Adding the identity to the input covariance increases the output determinant. -/
theorem cut_det_le_replacement (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosSemidef) :
    (1 + B * K * Bᵀ).det ≤ (1 + B * (1 + K) * Bᵀ).det := by
  have h := det_le_add_psd (PosDef.one.add_posSemidef (cut_psd B hK)) (gram_psd B)
  convert h using 2
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  abel

/-- The excess determinant from using `I + K` in place of `I` is bounded by
`det (I + K)`, including when the input covariance is singular. -/
theorem replacement_det_le_independent_mul (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosSemidef) :
    (1 + B * (1 + K) * Bᵀ).det ≤ (1 + B * Bᵀ).det * (1 + K).det := by
  let A := 1 + B * Bᵀ
  have hA : A.PosDef := PosDef.one.add_posSemidef (gram_psd B)
  let R := CFC.sqrt K
  have hR : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).1.eq
  have hRR : R * R = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  let X := R * Bᵀ * A⁻¹ * (B * R)
  have hX : X.PosSemidef := by
    have h := hA.inv.posSemidef.conjTranspose_mul_mul_same (B * R)
    rw [conjTranspose_mul, hR, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hKX : (K - X).PosSemidef := by
    have h := (crossing_contraction B).conjTranspose_mul_mul_same R
    rw [hR, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hRR] at h
    simpa only [X, A, Matrix.mul_assoc] using h
  have hinner : (1 + X).det ≤ (1 + K).det := by
    have h := det_le_add_psd (PosDef.one.add_posSemidef hX) hKX
    simpa only [add_assoc, add_sub_cancel] using h
  have hfactor : (1 + B * (1 + K) * Bᵀ).det = A.det * (1 + X).det := by
    have h := det_add_mul (B * R) (R * Bᵀ) (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
    have he : B * (1 + K) * Bᵀ = B * Bᵀ + (B * R) * (R * Bᵀ) := by
      rw [← hRR, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [he, ← add_assoc]
    exact h
  rw [hfactor]
  exact mul_le_mul_of_nonneg_left hinner hA.det_pos.le

/-- The trace constraint gives the geometric-mean determinant bound. -/
theorem input_det_le_two_pow (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosSemidef)
    (htrace : K.trace ≤ m) : (1 + K).det ≤ (2 : ℝ) ^ m := by
  have hbase : ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    PosDef.one.smul (by norm_num)
  have hK' := PosDef.one.add_posSemidef hK
  have ht := Networks.Lupin.logDet_tangent hbase hK'
  have hi : ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    apply inv_eq_right_inv
    simp [smul_smul]
  rw [hi, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul, trace_add, trace_one,
    det_smul, det_one, mul_one, Fintype.card_fin] at ht
  exact (Real.log_le_log_iff hK'.det_pos (by positivity)).mp (by linarith)

/-- Gaussian log determinant in bits per real channel use, evaluated at the
output covariance after dividing by the noise variance. -/
def gaussianBits (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.log A.det / (2 * Real.log 2)

private theorem gaussianBits_le_add {A D : Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hA : A.PosDef) (hD : D.PosDef) (hdet : A.det ≤ D.det * (2 : ℝ) ^ k) :
    gaussianBits A ≤ gaussianBits D + (k : ℝ) / 2 := by
  have hl := Real.log_le_log hA.det_pos hdet
  rw [Real.log_mul hD.det_pos.ne' (pow_ne_zero _ (by norm_num)), Real.log_pow] at hl
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz : 0 < 2 * Real.log 2 := by positivity
  unfold gaussianBits
  apply (div_le_iff₀ hz).mpr
  calc
    _ ≤ Real.log D.det + (k : ℝ) * Real.log 2 := hl
    _ = _ := by field_simp [h2.ne']

/-- The covariance objective exceeds the independent-input objective by at
most half a bit per input coordinate. -/
theorem cut_bits_le_independent_add (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosSemidef) (htrace : K.trace ≤ m) :
    gaussianBits (1 + B * K * Bᵀ) ≤ gaussianBits (1 + B * Bᵀ) + (m : ℝ) / 2 := by
  have hK' := PosDef.one.add_posSemidef (cut_psd B hK)
  have hI := PosDef.one.add_posSemidef (gram_psd B)
  have hd := (cut_det_le_replacement B K hK).trans
    ((replacement_det_le_independent_mul B K hK).trans
      (mul_le_mul_of_nonneg_left (input_det_le_two_pow K hK htrace) hI.det_pos.le))
  exact gaussianBits_le_add hK' hI hd

/-- Doubling the variance of the identity noise costs between zero and half a
bit per output coordinate. Here `S` is the signal covariance. -/
theorem noise_doubling_penalty {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    0 ≤ gaussianBits (1 + S) - gaussianBits (1 + (1 / 2 : ℝ) • S) ∧
    gaussianBits (1 + S) - gaussianBits (1 + (1 / 2 : ℝ) • S) ≤ (n : ℝ) / 2 := by
  let D := 1 + (1 / 2 : ℝ) • S
  have hhalf := hS.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hD : D.PosDef := PosDef.one.add_posSemidef hhalf
  have hA := PosDef.one.add_posSemidef hS
  change 0 ≤ gaussianBits (1 + S) - gaussianBits D ∧
    gaussianBits (1 + S) - gaussianBits D ≤ (n : ℝ) / 2
  constructor
  · have h := det_le_add_psd hD hhalf
    have he : D + (1 / 2 : ℝ) • S = 1 + S := by
      simp only [D, add_assoc, ← add_smul]
      norm_num
    rw [he] at h
    have hz : 0 ≤ 2 * Real.log 2 := by positivity
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Real.log_le_log hD.det_pos h) hz)
  · have h := det_le_add_psd hA PosSemidef.one
    have he : (1 + S) + 1 = (2 : ℝ) • D := by
      simp only [D, smul_add, smul_smul]
      norm_num
      rw [two_smul]
      abel
    rw [he, det_smul, Fintype.card_fin, mul_comm] at h
    exact sub_le_iff_le_add'.mpr (gaussianBits_le_add hA hD h)

end Networks.CutUpper
