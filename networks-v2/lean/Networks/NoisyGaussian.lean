import Networks.CutUpper
import Capacity.NoiseComparison

/-! Entropy and determinant estimates for independent unit Gaussian inputs
and unit Gaussian quantization noise at the relays of a network cut. -/

noncomputable section

namespace Networks.NoisyGaussian

open Matrix ProbabilityTheory
open scoped MatrixOrder
open CutUpper (gaussianBits)
open Capacity.NoiseComparison (differentialEntropy gaussian_entropy)

/-- The determinant increases when a positive semidefinite matrix is added
    to a positive definite one. -/
theorem det_le_add_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A D : Matrix ι ι ℝ} (hA : A.PosDef) (hD : D.PosSemidef) :
    A.det ≤ (A + D).det := by
  have hAD := hA.add_posSemidef hD
  have ht := Networks.Lupin.logDet_tangent hAD hA
  have hn := Networks.Lupin.trace_product_nonneg hAD.inv.posSemidef hD
  have hi := nonsing_inv_mul (A + D) (isUnit_iff_ne_zero.mpr hAD.det_pos.ne')
  have htrace := congrArg Matrix.trace hi
  rw [Matrix.mul_add, trace_add, trace_one] at htrace
  exact (Real.log_le_log_iff hA.det_pos hAD.det_pos).mp (by linarith)

variable {m n : ℕ}

/-- The physical noise has variance one. The coordinates marked `true`
    have independent variance-one quantization noise as well. -/
def noiseCov (q : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => if q i then 2 else 1)

theorem noiseCov_posDef (q : Fin n → Bool) : (noiseCov q).PosDef := by
  apply posDef_diagonal_iff.mpr
  intro i
  cases q i <;> norm_num

theorem noiseCov_inv_posSemidef (q : Fin n → Bool) : (noiseCov q)⁻¹.PosSemidef :=
  (noiseCov_posDef q).inv.posSemidef

/-- Keeping an observation unquantized can only increase its precision. -/
theorem half_identity_le_precision (q : Fin n → Bool) :
    ((noiseCov q)⁻¹ - (1 / 2 : ℝ) • 1).PosSemidef := by
  let d : Fin n → ℝ := fun i => if q i then 1 / 2 else 1
  have hi : (noiseCov q)⁻¹ = diagonal d := by
    apply Matrix.inv_eq_right_inv
    rw [noiseCov, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    cases h : q i <;> norm_num [h, d]
  rw [hi, ← diagonal_one, ← diagonal_smul, diagonal_sub]
  apply posSemidef_diagonal_iff.mpr
  intro i
  cases h : q i <;> norm_num [h, d]

private theorem conjugate_psd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) {D : Matrix ι ι ℝ} (hD : D.PosSemidef) :
    (Bᵀ * D * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same B

private theorem gram_psd (B : Matrix (Fin n) (Fin m) ℝ) :
    (B * Bᵀ).PosSemidef := by
  simpa only [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.one (R := ℝ) (n := Fin m)).mul_mul_conjTranspose_same B

/-- The entropy gain in bits for a centered Gaussian observation and its
    centered Gaussian noise. -/
def entropyGainBits (A D : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (differentialEntropy (multivariateGaussian 0 A) -
    differentialEntropy (multivariateGaussian 0 D)) / Real.log 2

theorem entropyGainBits_eq (A D : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (hD : D.PosDef) :
    entropyGainBits A D = gaussianBits A - gaussianBits D := by
  unfold entropyGainBits gaussianBits
  have ha := gaussian_entropy A hA
  have hd := gaussian_entropy D hD
  field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne']
  linarith

/-- Signal entropy difference after the known inputs have been removed.
    The destination coordinate is marked `false` in `q`. -/
def signalEntropyBits (B : Matrix (Fin n) (Fin m) ℝ) (q : Fin n → Bool) : ℝ :=
  entropyGainBits (noiseCov q + B * Bᵀ) (noiseCov q)

/-- Sylvester's determinant identity writes the signal evaluation on the
    input space using the actual diagonal noise precision. -/
theorem signalEntropyBits_eq (B : Matrix (Fin n) (Fin m) ℝ) (q : Fin n → Bool) :
    signalEntropyBits B q = gaussianBits (1 + Bᵀ * (noiseCov q)⁻¹ * B) := by
  let D := noiseCov q
  have hD : D.PosDef := noiseCov_posDef q
  have hA := hD.add_posSemidef (gram_psd B)
  have hM := PosDef.one.add_posSemidef (conjugate_psd B hD.inv.posSemidef)
  have he := det_add_mul B Bᵀ (isUnit_iff_ne_zero.mpr hD.det_pos.ne')
  change signalEntropyBits B q = gaussianBits (1 + Bᵀ * D⁻¹ * B)
  change entropyGainBits (D + B * Bᵀ) D = _
  rw [entropyGainBits_eq _ _ hA hD]
  unfold gaussianBits
  rw [he, Real.log_mul hD.det_pos.ne' hM.det_pos.ne', add_div, add_sub_cancel_left]

/-- Keeping the destination raw gives at least the signal information of
    the test channel that doubles the observation variance everywhere. -/
theorem uniform_signal_le (B : Matrix (Fin n) (Fin m) ℝ) (q : Fin n → Bool) :
    gaussianBits (1 + (1 / 2 : ℝ) • (B * Bᵀ)) ≤ signalEntropyBits B q := by
  let A := 1 + (1 / 2 : ℝ) • (Bᵀ * B)
  have hG : (Bᵀ * B).PosSemidef := by
    simpa only [Matrix.mul_one] using conjugate_psd B PosSemidef.one
  have hA : A.PosDef := PosDef.one.add_posSemidef (hG.smul (by norm_num))
  have hD := conjugate_psd B (half_identity_le_precision q)
  have he : A + Bᵀ * ((noiseCov q)⁻¹ - (1 / 2 : ℝ) • 1) * B =
      1 + Bᵀ * (noiseCov q)⁻¹ * B := by
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
    abel
  have hd := det_le_add_psd hA hD
  rw [he] at hd
  have hs : (1 + (1 / 2 : ℝ) • (B * Bᵀ)).det = A.det := by
    simpa only [A, Matrix.smul_mul, Matrix.mul_smul] using
      det_one_add_mul_comm ((1 / 2 : ℝ) • B) Bᵀ
  rw [signalEntropyBits_eq]
  unfold gaussianBits
  rw [hs]
  exact div_le_div_of_nonneg_right (Real.log_le_log hA.det_pos hd) (by positivity)

/-- The mixed raw and quantized observations lose at most half a bit per
    coordinate on the receiver side of the cut. -/
theorem signalEntropyBits_lower (B : Matrix (Fin n) (Fin m) ℝ) (q : Fin n → Bool) :
    gaussianBits (1 + B * Bᵀ) - (n : ℝ) / 2 ≤ signalEntropyBits B q := by
  have h := (CutUpper.noise_doubling_penalty (gram_psd B)).2
  exact (by linarith only [h] : gaussianBits (1 + B * Bᵀ) - (n : ℝ) / 2 ≤
    gaussianBits (1 + (1 / 2 : ℝ) • (B * Bᵀ))).trans (uniform_signal_le B q)

/-- Entropy gain from compressing `k` independent unit observation noises
    with `k` independent unit quantization noises. -/
def compressionEntropyBits (k : ℕ) : ℝ :=
  entropyGainBits ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) 1

theorem compressionEntropyBits_eq (k : ℕ) : compressionEntropyBits k = (k : ℝ) / 2 := by
  unfold compressionEntropyBits
  rw [entropyGainBits_eq _ _ (PosDef.one.smul (by norm_num)) PosDef.one]
  simp only [gaussianBits, det_smul, det_one, mul_one, Fintype.card_fin, Real.log_pow,
    Real.log_one, zero_div, sub_zero]
  field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne']

theorem compressionEntropyBits_le {k m : ℕ} (hkm : k ≤ m) :
    compressionEntropyBits k ≤ (m : ℝ) / 2 := by
  rw [compressionEntropyBits_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hkm) (by norm_num)

/-- Cutwise Gaussian entropy estimate with `k` transmitting relays and
    `m` transmitting nodes, counting the source. -/
theorem signal_sub_compression_lower (B : Matrix (Fin n) (Fin m) ℝ)
    (q : Fin n → Bool) {k : ℕ} (hkm : k ≤ m) :
    gaussianBits (1 + B * Bᵀ) - ((m : ℝ) + n) / 2 ≤
      signalEntropyBits B q - compressionEntropyBits k := by
  linarith only [signalEntropyBits_lower B q, compressionEntropyBits_le hkm]

end Networks.NoisyGaussian
