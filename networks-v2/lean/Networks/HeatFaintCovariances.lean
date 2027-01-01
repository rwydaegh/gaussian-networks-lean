import Networks.HeatClipLogDet
import Networks.HeatCrossResolvent

/-! Conditional covariances of the Gaussian reference for the two weak
observations, with bounds independent of the block dimension. -/

noncomputable section

namespace Networks.Heat

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C S R U V : Matrix ι ι ℝ} {s : ℝ}

/-- Covariance of the reference (B') conditional on (Y'=B'+W). -/
def faintForwardCovariance (R U : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  R - R * (R + U)⁻¹ * R

/-- Covariance of the reference auxiliary output conditional on the weak output. -/
def faintReverseCovariance (R U V : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ :=
  R + U - s • (R * V⁻¹ * R)

/-- The forward conditional covariance in the jointly Gaussian regression formula. -/
theorem faintForwardCovariance_eq_schur (hR : R.IsHermitian) :
    R - R * (R + U)⁻¹ * Rᵀ = faintForwardCovariance R U := by
  have hr : Rᵀ = R := by simpa only [conjTranspose_eq_transpose_of_trivial] using hR.eq
  rw [hr, faintForwardCovariance]

/-- The reverse conditional covariance uses the cross-covariance (sqrt{s}R). -/
theorem faintReverseCovariance_eq_schur (hR : R.IsHermitian) (hs : 0 ≤ s) :
    R + U - (Real.sqrt s • R) * V⁻¹ * (Real.sqrt s • R)ᵀ =
      faintReverseCovariance R U V s := by
  have hr : Rᵀ = R := by simpa only [conjTranspose_eq_transpose_of_trivial] using hR.eq
  rw [faintReverseCovariance, transpose_smul, hr, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← pow_two, Real.sq_sqrt hs]

/-- The conditional covariance of one independent Gaussian summand is
the inverse of the sum of the two precision matrices. -/
theorem faintForwardCovariance_eq_inv (hR : R.PosDef) (hU : U.PosDef) :
    faintForwardCovariance R U = (R⁻¹ + U⁻¹)⁻¹ := by
  have hr := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hu := isUnit_iff_ne_zero.mpr hU.det_pos.ne'
  have hy := isUnit_iff_ne_zero.mpr (hR.add_posSemidef hU.posSemidef).det_pos.ne'
  have hJ : R * (R + U)⁻¹ * (R + U) = R := by
    rw [mul_assoc, nonsing_inv_mul _ hy, mul_one]
  have he : faintForwardCovariance R U = R * (R + U)⁻¹ * U := by
    calc
      _ = R * (R + U)⁻¹ * (R + U) - R * (R + U)⁻¹ * R := by
        rw [hJ, faintForwardCovariance]
      _ = _ := by rw [mul_add, add_sub_cancel_left]
  symm
  apply inv_eq_left_inv
  rw [he, mul_assoc (R * (R + U)⁻¹) U, mul_add, mul_nonsing_inv _ hu]
  have hfactor : U * R⁻¹ + 1 = (R + U) * R⁻¹ := by
    rw [add_mul, mul_nonsing_inv _ hr, add_comm]
  rw [hfactor, ← mul_assoc, hJ, mul_nonsing_inv _ hr]

theorem faintForwardCovariance_posDef (hR : R.PosDef) (hU : U.PosDef) :
    (faintForwardCovariance R U).PosDef := by
  rw [faintForwardCovariance_eq_inv hR hU]
  exact (hR.inv.add_posSemidef hU.inv.posSemidef).inv

private theorem covarianceSandwich_nonneg (hR : R.IsHermitian) (hV : V.PosDef) :
    (R * V⁻¹ * R).PosSemidef := by
  simpa only [hR.eq] using hV.inv.posSemidef.conjTranspose_mul_mul_same R

theorem faintForwardCovariance_le_left (hR : R.PosDef) (hU : U.PosDef) :
    faintForwardCovariance R U ≤ R := by
  apply Matrix.le_iff.mpr
  simpa only [faintForwardCovariance, sub_sub_cancel] using
    covarianceSandwich_nonneg hR.isHermitian (hR.add_posSemidef hU.posSemidef)

theorem faintReverseCovariance_le_sum (hR : R.IsHermitian) (hV : V.PosDef) (hs : 0 ≤ s) :
    faintReverseCovariance R U V s ≤ R + U := by
  apply Matrix.le_iff.mpr
  simpa only [faintReverseCovariance, sub_sub_cancel] using
    (covarianceSandwich_nonneg hR hV).smul hs

/-- In the reverse direction, the conditional covariance retains at least the
covariance of the fresh noise and the independent signal in (W). -/
theorem faintReverseCovariance_ge_noise (hR : R.PosDef) (hs : 0 < s) (hRV : s • R ≤ V) :
    U ≤ faintReverseCovariance R U V s := by
  have hRI := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hP := HeatClip.inv_antitone (hR.smul hs) hRV
  rw [HeatClip.inv_smul_pos hR hs] at hP
  have h := (Matrix.le_iff.mp hP).smul hs.le
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at h
  have hc := h.conjTranspose_mul_mul_same R
  rw [hR.isHermitian.eq, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_nonsing_inv _ hRI, one_mul] at hc
  apply Matrix.le_iff.mpr
  unfold faintReverseCovariance
  convert hc using 1
  abel

/-- The forward conditional covariance is positive definite and has
operator norm at most (3.1) for the capped reference. -/
theorem faintForwardCovariance_bounds (hC : C.PosSemidef) (hS : S.PosSemidef)
    (hSle : S ≤ (1 / 10 : ℝ) • (1 : Matrix ι ι ℝ)) :
    let R := (3 : ℝ) • (1 : Matrix ι ι ℝ) + S
    let U := 1 + C
    (faintForwardCovariance R U).PosDef ∧ ‖faintForwardCovariance R U‖ ≤ 31 / 10 := by
  intro R U
  have hR : R.PosDef := (PosDef.one.smul (by norm_num : (0 : ℝ) < 3)).add_posSemidef hS
  have hU : U.PosDef := PosDef.one.add_posSemidef hC
  have hK := faintForwardCovariance_posDef hR hU
  refine ⟨hK, cross_opNorm_le_of_psd_le_smul_one (by norm_num) hK.posSemidef ?_⟩
  apply (faintForwardCovariance_le_left hR hU).trans
  change (3 : ℝ) • (1 : Matrix ι ι ℝ) + S ≤ (31 / 10 : ℝ) • 1
  rw [show (31 / 10 : ℝ) = 3 + 1 / 10 by norm_num, add_smul]
  exact add_le_add le_rfl hSle

/-- The reverse conditional covariance is positive definite and has
operator norm at most (4.2). The scalar noise in the weak observation
can have any strictly positive variance. -/
theorem faintReverseCovariance_bounds (hC : C.PosSemidef) (hS : S.PosSemidef)
    (hCle : C ≤ (1 / 10 : ℝ) • (1 : Matrix ι ι ℝ))
    (hSle : S ≤ (1 / 10 : ℝ) • (1 : Matrix ι ι ℝ)) (hs : 0 < s) (hs3 : 3 * s ≤ 1) :
    let R := (3 : ℝ) • (1 : Matrix ι ι ℝ) + S
    let U := 1 + C
    let V := 1 + s • S
    (faintReverseCovariance R U V s).PosDef ∧ ‖faintReverseCovariance R U V s‖ ≤ 21 / 5 := by
  intro R U V
  have hR : R.PosDef := (PosDef.one.smul (by norm_num : (0 : ℝ) < 3)).add_posSemidef hS
  have hU : U.PosDef := PosDef.one.add_posSemidef hC
  have hV : V.PosDef := PosDef.one.add_posSemidef (hS.smul hs.le)
  have hRV : s • R ≤ V := by
    apply Matrix.le_iff.mpr
    change (1 + s • S - s • ((3 : ℝ) • (1 : Matrix ι ι ℝ) + S)).PosSemidef
    have h := (PosSemidef.one (n := ι) (R := ℝ)).smul (sub_nonneg.mpr hs3)
    rw [smul_add, smul_smul, mul_comm s 3]
    rw [sub_smul, one_smul] at h
    convert h using 1
    abel
  let J := faintReverseCovariance R U V s
  have hLo : U ≤ J := faintReverseCovariance_ge_noise hR hs hRV
  have hJ : J.PosDef := by
    have h := hU.add_posSemidef (Matrix.le_iff.mp hLo)
    rwa [add_sub_cancel] at h
  have hRle : R ≤ (31 / 10 : ℝ) • (1 : Matrix ι ι ℝ) := by
    change (3 : ℝ) • (1 : Matrix ι ι ℝ) + S ≤ _
    rw [show (31 / 10 : ℝ) = 3 + 1 / 10 by norm_num, add_smul]
    exact add_le_add le_rfl hSle
  have hUle : U ≤ (11 / 10 : ℝ) • (1 : Matrix ι ι ℝ) := by
    change 1 + C ≤ _
    rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num, add_smul, one_smul]
    exact add_le_add le_rfl hCle
  have hSum := add_le_add hRle hUle
  rw [← add_smul, show (31 / 10 : ℝ) + 11 / 10 = 21 / 5 by norm_num] at hSum
  exact ⟨hJ, cross_opNorm_le_of_psd_le_smul_one (by norm_num) hJ.posSemidef
    ((faintReverseCovariance_le_sum hR.isHermitian hV hs.le).trans hSum)⟩

end Networks.Heat
