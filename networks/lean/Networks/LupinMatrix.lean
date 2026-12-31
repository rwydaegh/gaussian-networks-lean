import Networks.LupinScalar
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Gaussian covariance comparison

The threshold is spectral, including the endpoint T/2. All traces are ordinary
traces. The two positive matrices in the log determinant loss may have different
eigenbases and either may be singular.
-/

noncomputable section

namespace Networks.Lupin

open Matrix Unitary
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C D X Z : Matrix ι ι ℝ}

private theorem conj_psd (U : Matrix.unitaryGroup ι ℝ) {A : Matrix ι ι ℝ} :
    (conjStarAlgAut ℝ _ U A).PosSemidef ↔ A.PosSemidef :=
  (isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff

private theorem conj_trace (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (conjStarAlgAut ℝ _ U A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

private theorem conj_det (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (conjStarAlgAut ℝ _ U A).det = A.det := by
  rw [conjStarAlgAut_apply, ← coe_star, det_mul, det_mul, mul_comm (U : Matrix ι ι ℝ).det,
    mul_assoc, ← det_mul, coe_mul_star_self, det_one, mul_one]

theorem trace_product_nonneg (hC : C.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ (C * D).trace := by
  let R := CFC.sqrt D
  have hh : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).1.eq
  have he : R * R = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  rw [← he, trace_mul_cycle']
  simpa only [hh, mul_assoc] using (hC.conjTranspose_mul_mul_same R).trace_nonneg

theorem trace_product_mono (hX : X.PosSemidef) (hD : D.PosSemidef)
    (hCX : (C - X).PosSemidef) (hDZ : (D - Z).PosSemidef) :
    (X * Z).trace ≤ (C * D).trace := by
  have ha := trace_product_nonneg hX hDZ
  have hb := trace_product_nonneg hCX hD
  rw [mul_sub, trace_sub] at ha
  rw [sub_mul, trace_sub] at hb
  linarith

/-- Domination suffices for the graph estimate. -/
theorem projection_overlap (hX : X.PosSemidef) (hD : D.PosSemidef)
    (hCX : ((2 : ℝ) • C - X).PosSemidef) (hDZ : ((2 : ℝ) • D - Z).PosSemidef) :
    (X * Z).trace ≤ 4 * (C * D).trace := by
  have h := trace_product_mono hX (hD.smul (by norm_num : (0 : ℝ) ≤ 2)) hCX hDZ
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at h
  linarith

def activeAt (T x : ℝ) : ℝ := if x < T / 2 then 0 else 1

/-- Orthogonal projection onto the eigenvalues at least T/2. -/
def thresholdAt (T : ℝ) (hC : C.PosSemidef) : Matrix ι ι ℝ :=
  conjStarAlgAut ℝ _ hC.isHermitian.eigenvectorUnitary
    (diagonal (fun i => activeAt T (hC.isHermitian.eigenvalues i)))

theorem thresholdAt_psd (T : ℝ) (hC : C.PosSemidef) : (thresholdAt T hC).PosSemidef := by
  rw [thresholdAt, conj_psd, posSemidef_diagonal_iff]
  intro i
  unfold activeAt
  split <;> norm_num

theorem thresholdAt_projector (T : ℝ) (hC : C.PosSemidef) :
    (thresholdAt T hC)ᵀ = thresholdAt T hC ∧ thresholdAt T hC * thresholdAt T hC = thresholdAt T hC := by
  constructor
  · simpa only [conjTranspose_eq_transpose_of_trivial] using (thresholdAt_psd T hC).isHermitian.eq
  · rw [thresholdAt, ← map_mul, diagonal_mul_diagonal]
    congr 2
    funext i
    simp only [activeAt]
    split <;> norm_num

private theorem threshold_diag (T : ℝ) (hC : C.PosSemidef) :
    conjStarAlgAut ℝ _ (star hC.isHermitian.eigenvectorUnitary) (thresholdAt T hC) =
      diagonal (fun i => activeAt T (hC.isHermitian.eigenvalues i)) := by
  rw [thresholdAt, ← conjStarAlgAut_symm, StarAlgEquiv.symm_apply_apply]

theorem thresholdAt_le_double (T : ℝ) (hC : C.PosSemidef) :
    ((2 : ℝ) • C - T • thresholdAt T hC).PosSemidef := by
  let U := star hC.isHermitian.eigenvectorUnitary
  rw [← conj_psd U, map_sub, map_smul, map_smul, threshold_diag,
    hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary,
    ← diagonal_smul, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, activeAt, RCLike.ofReal_real_eq_id, Function.id_comp]
  split <;> linarith [hC.eigenvalues_nonneg i]

theorem thresholdAt_overlap {T : ℝ} (hT : 0 ≤ T) (hC : C.PosSemidef)
    (hD : D.PosSemidef) :
    T ^ 2 * (thresholdAt T hC * thresholdAt T hD).trace ≤ 4 * (C * D).trace := by
  have h := projection_overlap ((thresholdAt_psd T hC).smul hT) hD
    (thresholdAt_le_double T hC) (thresholdAt_le_double T hD)
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at h
  rwa [sq, mul_assoc]

abbrev threshold (hC : C.PosSemidef) := thresholdAt 1 hC

theorem threshold_psd (hC : C.PosSemidef) : (threshold hC).PosSemidef :=
  thresholdAt_psd 1 hC

theorem threshold_projector (hC : C.PosSemidef) :
    (threshold hC)ᵀ = threshold hC ∧ threshold hC * threshold hC = threshold hC :=
  thresholdAt_projector 1 hC

theorem threshold_le_double (hC : C.PosSemidef) :
    ((2 : ℝ) • C - threshold hC).PosSemidef := by
  simpa only [one_smul] using thresholdAt_le_double 1 hC

theorem threshold_overlap (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (threshold hC * threshold hD).trace ≤ 4 * (C * D).trace :=
  projection_overlap (threshold_psd hC) hD (threshold_le_double hC) (threshold_le_double hD)

private theorem log_det_le {J : Matrix ι ι ℝ} (hJ : J.PosDef) :
    Real.log J.det ≤ J.trace - Fintype.card ι := by
  rw [hJ.isHermitian.det_eq_prod_eigenvalues, hJ.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hJ.eigenvalues_pos i).ne')]
  calc
    _ ≤ ∑ i, (hJ.isHermitian.eigenvalues i - 1) :=
      Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hJ.eigenvalues_pos i)
    _ = _ := by simp [Finset.sum_sub_distrib]

private theorem log_det_one_sub (hC : C.PosSemidef) (hC' : (1 - C).PosDef)
    (hD' : (1 - D).PosSemidef) :
    Real.log (1 - C * D).det ≤ -(C * D).trace ∧ 0 < (1 - C * D).det := by
  let R := CFC.sqrt C
  have hh : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).1.eq
  have he : R * R = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hp := hC'.add_posSemidef (hD'.conjTranspose_mul_mul_same R)
  rw [hh, mul_sub, mul_one, sub_mul, he, sub_add_sub_cancel] at hp
  have hd : (1 - C * D).det = (1 - R * D * R).det := by
    rw [← he, mul_assoc, det_one_sub_mul_comm]
  rw [hd]
  refine ⟨?_, hp.det_pos⟩
  have h := log_det_le hp
  rw [trace_sub, trace_one, trace_mul_cycle, he] at h
  linarith

variable {r q : ℝ}

/-- The attenuated covariance at positive scalar noise level r. -/
def gain (r : ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ := X * (r • 1 + X)⁻¹

omit [Fintype ι] in
private theorem noise_pd (hr : 0 < r) (hX : X.PosSemidef) :
    (r • 1 + X).PosDef :=
  (PosDef.one.smul hr).add_posSemidef hX

private theorem gain_right (hr : 0 < r) (hX : X.PosSemidef) :
    gain r X * (r • 1 + X) = X := by
  rw [gain, mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (noise_pd hr hX).det_pos.ne'),
    mul_one]

private theorem gain_compl (hr : 0 < r) (hX : X.PosSemidef) :
    1 - gain r X = r • (r • 1 + X)⁻¹ := by
  have h := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (noise_pd hr hX).det_pos.ne')
  rw [add_mul, Matrix.smul_mul, one_mul] at h
  exact sub_eq_of_eq_add h.symm

private theorem gain_left (hr : 0 < r) (hX : X.PosSemidef) :
    (r • 1 + X) * gain r X = X := by
  have h := congrArg (fun A => (r • 1 + X) * A) (gain_compl hr hX)
  simp only [mul_sub, mul_one, Matrix.mul_smul, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (noise_pd hr hX).det_pos.ne')] at h
  rw [sub_eq_iff_eq_add] at h
  exact (add_left_cancel h).symm

private theorem gain_compl_pd (hr : 0 < r) (hX : X.PosSemidef) :
    (1 - gain r X).PosDef := by
  rw [gain_compl hr hX]
  exact (noise_pd hr hX).inv.smul hr

omit [Fintype ι] in
private theorem scalar_plus_diag (r : ℝ) (x : ι → ℝ) :
    r • (1 : Matrix ι ι ℝ) + diagonal x = diagonal (fun i => r + x i) := by
  rw [← diagonal_one, ← diagonal_smul, diagonal_add]
  simp

private theorem gain_diag (hr : 0 < r) (hX : X.PosSemidef)
    (U : Matrix.unitaryGroup ι ℝ) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (he : conjStarAlgAut ℝ _ U X = diagonal x) :
    conjStarAlgAut ℝ _ U (gain r X) = diagonal (fun i => x i / (r + x i)) := by
  let e := conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hp := congrArg e (gain_right hr hX)
  rw [map_mul, map_add, map_smul, map_one, he, scalar_plus_diag] at hp
  have hd : diagonal (fun i => r + x i) * diagonal (fun i => (r + x i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (show r + x i ≠ 0 by linarith [hx i])
  have hg := congrArg (fun M => M * diagonal (fun i => (r + x i)⁻¹)) hp
  simp only [mul_assoc, hd, mul_one, diagonal_mul_diagonal] at hg
  exact hg

theorem gain_psd (hr : 0 < r) (hX : X.PosSemidef) : (gain r X).PosSemidef := by
  let U := star hX.isHermitian.eigenvectorUnitary
  rw [← conj_psd U, gain_diag hr hX U _ hX.eigenvalues_nonneg
      hX.isHermitian.conjStarAlgAut_star_eigenvectorUnitary, posSemidef_diagonal_iff]
  intro i
  exact div_nonneg (hX.eigenvalues_nonneg i) (add_nonneg hr.le (hX.eigenvalues_nonneg i))

theorem gain_lower (hr : 0 < r) (hX : X.PosSemidef)
    (hcap : (q • 1 - X).PosSemidef) :
    (gain r X - (r + q)⁻¹ • X).PosSemidef := by
  let U := star hX.isHermitian.eigenvectorUnitary
  let x := hX.isHermitian.eigenvalues
  have he : conjStarAlgAut ℝ _ U X = diagonal x :=
    hX.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hc := (conj_psd U).mpr hcap
  rw [map_sub, map_smul, map_one, he, ← diagonal_one, ← diagonal_smul, diagonal_sub,
      posSemidef_diagonal_iff] at hc
  rw [← conj_psd U, map_sub, map_smul, he, gain_diag hr hX U x hX.eigenvalues_nonneg he,
    ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  have hx : 0 ≤ x i := hX.eigenvalues_nonneg i
  have hi : x i ≤ q := sub_nonneg.mp (by simpa using hc i)
  simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left hx (by linarith) (by linarith))

/-- The noncommuting log determinant loss in the comparison with clean noise.
The middle determinant is reduced to a positive definite symmetric matrix
by the determinant identity det(I-AB) = det(I-BA). -/
theorem logDet_loss (hr : 0 < r) (hX : X.PosSemidef) (hZ : Z.PosSemidef) :
    Real.log (r • 1 + X + Z).det - Real.log (r • 1 + Z).det ≤
      Real.log (r • 1 + X).det - Real.log (r • (1 : Matrix ι ι ℝ)).det -
        (gain r X * gain r Z).trace := by
  obtain ⟨hl, hp⟩ := log_det_one_sub (gain_psd hr hX) (gain_compl_pd hr hX)
    (gain_compl_pd hr hZ).posSemidef
  have he : (r • 1 + X) * (1 - gain r X * gain r Z) * (r • 1 + Z) =
      (r • (1 : Matrix ι ι ℝ)) * (r • 1 + X + Z) := by
    rw [mul_sub, mul_one, ← mul_assoc, gain_left hr hX, sub_mul, mul_assoc X,
      gain_right hr hZ]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    abel
  have he' := congrArg (fun A => Real.log A.det) he
  have hX' := (noise_pd hr hX).det_pos
  have hZ' := (noise_pd hr hZ).det_pos
  have hr' : 0 < (r • (1 : Matrix ι ι ℝ)).det := (PosDef.one.smul hr).det_pos
  have hs := ((noise_pd hr hX).add_posSemidef hZ).det_pos
  simp only [det_mul, Real.log_mul (mul_pos hX' hp).ne' hZ'.ne',
    Real.log_mul hX'.ne' hp.ne', Real.log_mul hr'.ne' hs.ne'] at he'
  linarith

/-- Supporting tangent to the log determinant at a positive definite matrix. -/
theorem logDet_tangent (hX : X.PosDef) (hZ : Z.PosDef) :
    Real.log Z.det - Real.log X.det ≤ (X⁻¹ * Z).trace - Fintype.card ι := by
  let R := CFC.sqrt X⁻¹
  have hh : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X⁻¹)).1.eq
  have he : R * R = X⁻¹ := CFC.sqrt_mul_sqrt_self X⁻¹ hX.inv.posSemidef.nonneg
  have hd : (R * Z * R).det = X.det⁻¹ * Z.det := by
    rw [det_mul, det_mul, mul_right_comm, ← det_mul R R, he, det_nonsing_inv, Ring.inverse_eq_inv]
  have hp := hZ.posSemidef.conjTranspose_mul_mul_same R
  rw [hh] at hp
  have h := log_det_le (hp.posDef_iff_isUnit.mpr (by
    rw [isUnit_iff_isUnit_det, hd, isUnit_iff_ne_zero]
    exact (mul_pos (inv_pos.mpr hX.det_pos) hZ.det_pos).ne'))
  rw [hd, Real.log_mul (inv_ne_zero hX.det_pos.ne') hZ.det_pos.ne', Real.log_inv,
    trace_mul_cycle, he] at h
  linarith

/-- Hadamard's inequality in logarithmic form. -/
theorem logDet_diagonal_bound (hX : X.PosDef) :
    Real.log X.det ≤ ∑ i, Real.log (X i i) := by
  let d : ι → ℝ := fun i => X i i
  have hd (i : ι) : 0 < d i := hX.diag_pos
  have hi : (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
    apply inv_eq_right_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i).ne'
  have ht : ((diagonal d)⁻¹ * X).trace = Fintype.card ι := by
    rw [hi]
    calc
      _ = ∑ _ : ι, (1 : ℝ) := by
        simp only [trace, diag_apply, diagonal_mul]
        exact Finset.sum_congr rfl fun i _ => inv_mul_cancel₀ (hd i).ne'
      _ = _ := by simp
  have h := logDet_tangent (posDef_diagonal_iff.mpr hd) hX
  rw [ht, sub_self, det_diagonal, Real.log_prod (fun i _ => (hd i).ne')] at h
  exact sub_nonpos.mp h

private theorem score_diagonal (hr : 0 < r)
    (U : Matrix.unitaryGroup ι ℝ) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (he : conjStarAlgAut ℝ _ U X = diagonal x) :
    Real.log (r • 1 + X).det - Real.log (r • (1 : Matrix ι ι ℝ)).det =
      ∑ i, Real.log (1 + x i / r) := by
  rw [← conj_det U (r • 1 + X), map_add, map_smul, map_one, he, scalar_plus_diag,
    ← diagonal_one, ← diagonal_smul, det_diagonal, det_diagonal,
    Real.log_prod (fun i _ => (show r + x i ≠ 0 by linarith [hx i])),
    Real.log_prod (fun i _ => by simpa using hr.ne'), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  rw [← Real.log_div (by linarith [hx i]) hr.ne', add_div, div_self hr.ne']

private theorem sum_bound (hX : X.PosSemidef) (hZ : Z.PosSemidef)
    (U : Matrix.unitaryGroup ι ℝ) (x : ι → ℝ)
    (he : conjStarAlgAut ℝ _ U X = diagonal x) :
    Real.log (1 + X + Z).det ≤
      ∑ i, Real.log (1 + (x i + (conjStarAlgAut ℝ _ U Z) i i)) := by
  have hp := (PosDef.one.add_posSemidef ((conj_psd U).mpr hX)).add_posSemidef
    ((conj_psd U).mpr hZ)
  rw [← conj_det U (1 + X + Z), map_add, map_add, map_one]
  refine (logDet_diagonal_bound hp).trans_eq ?_
  simp only [he, Matrix.add_apply, diagonal_apply_eq, one_apply_eq, add_assoc]

/-- The diagonal under the signal eigenbasis is the only part of the second
covariance that contributes to the trace against a function of the signal. -/
private theorem diag_test (U : Matrix.unitaryGroup ι ℝ) (x : ι → ℝ)
    (he : conjStarAlgAut ℝ _ U X = diagonal x) (Z : Matrix ι ι ℝ) :
    (X * Z).trace = ∑ i, x i * (conjStarAlgAut ℝ _ U Z) i i := by
  rw [← conj_trace U (X * Z), map_mul, he]
  simp only [trace, diag_apply, diagonal_mul]

variable {t Q κ α β : ℝ} {S L : Matrix ι ι ℝ}

/-- The incoming matrix L contains the edge weights, before multiplication
by the common factor κt. The local covariance S keeps its exact denominator. -/
theorem incoming_loss (hr : 0 < r) (ht : 0 ≤ t) (hκ : 0 ≤ κ) (hQ : 0 ≤ t * Q)
    (hC : C.PosSemidef) (hS : S.PosSemidef) (hL : L.PosSemidef)
    (hcap : (q • 1 - C).PosSemidef)
    (hnoise : ((t * Q) • 1 - (κ * t) • (S + L)).PosSemidef) :
    κ * t / (r + t * Q) * (gain r C * S).trace +
      κ * t / ((r + q) * (r + t * Q)) * (C * L).trace ≤
        (gain r C * gain r ((κ * t) • (S + L))).trace := by
  have hZ := (hS.add hL).smul (mul_nonneg hκ ht)
  have hg := trace_product_nonneg (gain_psd hr hC) (gain_lower hr hZ hnoise)
  have hl := trace_product_nonneg (gain_lower hr hC hcap) hL
  rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_add, trace_sub, trace_smul,
    trace_smul, trace_add, smul_eq_mul, smul_eq_mul] at hg
  rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul] at hl
  have hw := mul_nonneg (div_nonneg (mul_nonneg hκ ht) (add_nonneg hr.le hQ)) hl
  simp only [div_eq_mul_inv, mul_inv] at hw ⊢
  linarith only [hg, hw]

/-- The priced score of one Gaussian vertex with added noise Z. -/
def gaussianScore (r α β : ℝ) (C S Z : Matrix ι ι ℝ) : ℝ :=
  Real.log (r • 1 + C + Z).det - Real.log (r • 1 + Z).det +
    Real.log (1 + C + S).det - Real.log (1 + C).det - α * C.trace - β * S.trace

private theorem trace_in_basis (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    M.trace = ∑ i, (conjStarAlgAut ℝ _ U M) i i := (conj_trace U M).symm

private theorem local_sum (hr : 0 < r) (hC : C.PosSemidef) (hS : S.PosSemidef)
    (U : Matrix.unitaryGroup ι ℝ) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (he : conjStarAlgAut ℝ _ U C = diagonal x) :
    Real.log (r • 1 + C).det - Real.log (r • (1 : Matrix ι ι ℝ)).det +
      Real.log (1 + C + S).det - Real.log (1 + C).det - α * C.trace - β * S.trace -
        κ * t / (r + t * Q) * (gain r C * S).trace ≤
      ∑ i, LupinScalar.score r t Q κ α β (x i + (conjStarAlgAut ℝ _ U S) i i) (x i) := by
  have h1 := score_diagonal zero_lt_one U x hx he
  simp only [one_smul, det_one, Real.log_one, sub_zero, div_one] at h1
  have hg := diag_test U _ (gain_diag hr hC U x hx he) S
  have htr := trace_in_basis U C
  simp only [he, diagonal_apply_eq] at htr
  rw [score_diagonal hr U x hx he, h1, hg, htr, trace_in_basis U S]
  have hh := sum_bound hC hS U x he
  refine le_trans (sub_le_sub (sub_le_sub (sub_le_sub (sub_le_sub
    (add_le_add (le_refl _) hh) (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)) ?_
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [LupinScalar.score, LupinScalar.G, div_eq_mul_inv, mul_inv]
  exact le_of_eq (by ring)

/-- Matrix comparison at an arbitrary threshold T/2. Only the displayed
one-dimensional estimate depends on the choice of prices. -/
theorem gaussianScore_le {T a b δ η : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (hκ : 0 ≤ κ) (hQ : 0 ≤ t * Q)
    (hC : C.PosSemidef) (hS : S.PosSemidef) (hL : L.PosSemidef)
    (hcap : (q • 1 - (C + S)).PosSemidef)
    (hnoise : ((t * Q) • 1 - (κ * t) • (S + L)).PosSemidef)
    (hpoint : ∀ s x : ℝ, 0 ≤ x → x ≤ s → s ≤ q →
      LupinScalar.score r t Q κ α β s x ≤
        (if x < T / 2 then b - δ * x else a - δ * (s - x)) - η * x * (s - x)) :
    gaussianScore r α β C S ((κ * t) • (S + L)) ≤
      a * (thresholdAt T hC).trace + b * (Fintype.card ι - (thresholdAt T hC).trace) -
        δ * (((1 - thresholdAt T hC) * C).trace + (thresholdAt T hC * S).trace) -
        η * (C * S).trace -
        κ * t / ((r + q) * (r + t * Q)) * (C * L).trace := by
  let U := star hC.isHermitian.eigenvectorUnitary
  let e := conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  let x := hC.isHermitian.eigenvalues
  let y (i : ι) := (e S) i i
  let u (i : ι) := activeAt T (x i)
  have he : e C = diagonal x := hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hp : e (thresholdAt T hC) = diagonal u := threshold_diag T hC
  have hx (i : ι) : 0 ≤ x i := hC.eigenvalues_nonneg i
  have hy (i : ι) : 0 ≤ y i := ((conj_psd U).mpr hS).diag_nonneg
  have hxy (i : ι) : x i + y i ≤ q := by
    have hc := (conj_psd U).mpr hcap
    rw [map_sub, map_smul, map_one, map_add, he] at hc
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq,
      mul_one, Matrix.add_apply, diagonal_apply_eq, sub_nonneg] using hc.diag_nonneg (i := i)
  have hsum : (∑ i, LupinScalar.score r t Q κ α β (x i + y i) (x i)) ≤
      a * (thresholdAt T hC).trace + b * (Fintype.card ι - (thresholdAt T hC).trace) -
        δ * (((1 - thresholdAt T hC) * C).trace + (thresholdAt T hC * S).trace) -
        η * (C * S).trace := by
    have htr := trace_in_basis U (thresholdAt T hC)
    have htc := trace_in_basis U C
    have hpc := diag_test U u hp C
    have hps := diag_test U u hp S
    have hcs := diag_test U x he S
    rw [hp] at htr
    rw [he] at htc hpc
    simp only [diagonal_apply_eq] at htr htc hpc
    have hn : (Fintype.card ι : ℝ) = ∑ _ : ι, (1 : ℝ) := by simp
    rw [sub_mul, one_mul, trace_sub, htc, hpc, hps, htr, hn, hcs]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := hpoint (x i + y i) (x i) (hx i) (le_add_of_nonneg_right (hy i)) (hxy i)
    refine hi.trans_eq ?_
    change _ = a * u i + b * (1 - u i) - δ * (x i - u i * x i + u i * y i) -
      η * (x i * y i)
    simp only [u, activeAt]
    split <;> ring
  have hc : (q • 1 - C).PosSemidef := by
    simpa only [← sub_sub, sub_add_cancel] using hcap.add hS
  have hg := logDet_loss hr hC ((hS.add hL).smul (mul_nonneg hκ ht))
  have hl := incoming_loss hr ht hκ hQ hC hS hL hc hnoise
  have hs := (local_sum (α := α) (β := β) (κ := κ) (t := t) (Q := Q)
    hr hC hS U x hx he).trans hsum
  unfold gaussianScore
  linarith only [hg, hl, hs]

/-- The small-signal loss with a common constant for all three terms.
Use L = ξ times the sum of incoming covariances. -/
theorem smallSignal_score_le {T a b : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (ht : 0 ≤ t) (hκ : 99 / 100 ≤ κ)
    (hQ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100) (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 10)
    (hC : C.PosSemidef) (hS : S.PosSemidef) (hL : L.PosSemidef)
    (hcap : (q • 1 - (C + S)).PosSemidef)
    (hnoise : ((t * Q) • 1 - (κ * t) • (S + L)).PosSemidef)
    (hpoint : ∀ s x : ℝ, 0 ≤ x → x ≤ s → s ≤ q →
      LupinScalar.score r t Q κ α β s x ≤ if x < T / 2
        then b - (t / 256) * (x * (s - x) + T * x)
        else a - (t / 256) * (x * (s - x) + T * (s - x))) :
    gaussianScore r α β C S ((κ * t) • (S + L)) ≤
      a * (thresholdAt T hC).trace + b * (Fintype.card ι - (thresholdAt T hC).trace) -
        (t / 256) * (T * (((1 - thresholdAt T hC) * C).trace +
          (thresholdAt T hC * S).trace) + (C * S).trace + (C * L).trace) := by
  have hc : t / 256 ≤ κ * t / ((r + q) * (r + t * Q)) := by
    have hu := mul_le_mul (show r + q ≤ 11 / 10 by linarith)
      (show r + t * Q ≤ 101 / 100 by linarith) (by linarith : 0 ≤ r + t * Q)
      (by norm_num : (0 : ℝ) ≤ 11 / 10)
    apply (le_div_iff₀ (mul_pos (by linarith : 0 < r + q)
      (by linarith : 0 < r + t * Q))).mpr
    have hm := mul_le_mul_of_nonneg_right
      (show (r + q) * (r + t * Q) / 256 ≤ κ by linarith) ht
    linarith only [hm]
  have hg := gaussianScore_le (T := T) (a := a) (b := b) (α := α) (β := β)
    (δ := t / 256 * T) (η := t / 256) hr ht (show 0 ≤ κ by linarith) hQ
    hC hS hL hcap hnoise (by
      intro s x hx hxs hs
      refine (hpoint s x hx hxs hs).trans_eq ?_
      split <;> ring)
  refine hg.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc (trace_product_nonneg hC hL)]

/-- Total covariance after spectral capping. -/
def spectralCap (q : ℝ) (hD : D.PosSemidef) : Matrix ι ι ℝ :=
  conjStarAlgAut ℝ _ hD.isHermitian.eigenvectorUnitary
    (diagonal (fun i => min (hD.isHermitian.eigenvalues i) q))

/-- Exact gain in the unperturbed component of the clipping estimate.
The common price p can in particular be chosen as 1/(1+T). -/
theorem spectralCap_gain (hD : D.PosSemidef) (hq : 0 ≤ q) (p : ℝ) :
    Real.log (1 + D).det - p * D.trace ≤
      Real.log (1 + spectralCap q hD).det - p * (spectralCap q hD).trace -
        (p - (1 + q)⁻¹) * (D - spectralCap q hD).trace := by
  let U := star hD.isHermitian.eigenvectorUnitary
  let x := hD.isHermitian.eigenvalues
  let y (i : ι) := min (x i) q
  have hx (i : ι) : 0 ≤ x i := hD.eigenvalues_nonneg i
  have hy (i : ι) : 0 ≤ y i := le_min (hx i) hq
  have he : conjStarAlgAut ℝ _ U D = diagonal x :=
    hD.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hf : conjStarAlgAut ℝ _ U (spectralCap q hD) = diagonal y := by
    unfold U spectralCap
    rw [← conjStarAlgAut_symm, StarAlgEquiv.symm_apply_apply]
  have h₁ := score_diagonal zero_lt_one U x hx he
  have h₂ := score_diagonal zero_lt_one U y hy hf
  simp only [one_smul, det_one, Real.log_one, sub_zero, div_one] at h₁ h₂
  rw [h₁, h₂, trace_sub, ← conj_trace U D, ← conj_trace U (spectralCap q hD),
    he, hf, trace_diagonal, trace_diagonal]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : x i ≤ q
  · simp [y, min_eq_left hi]
  have hr : 0 < 1 + q := by linarith
  have hs : 0 < 1 + x i := by linarith [hx i]
  have hl := Real.log_le_sub_one_of_pos (div_pos hs hr)
  rw [Real.log_div hs.ne' hr.ne', div_eq_mul_inv] at hl
  have hu := mul_inv_cancel₀ hr.ne'
  rw [show y i = q from min_eq_right (le_of_not_ge hi)]
  linarith only [hl, hu]

/-- The full single-vertex comparison after clipping in the small-signal
regime. The incoming covariance L already includes the edge weight ξ. -/
theorem draft_score_le {c z T γ : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1 / 1000000)
    (hQ₀ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100)
    (hκ : 99 / 100 ≤ κ) (hγ₀ : 49 / 100 ≤ γ) (hγ₁ : γ ≤ 51 / 100)
    (hr : r = 1 - γ * t)
    (hT : 0 < T) (hT₁ : T ≤ 1 / 100)
    (hcT : |c / r - T| ≤ t ^ 2 * T) (hzT : |z - T| ≤ t ^ 2 * T)
    (hC : C.PosSemidef) (hS : S.PosSemidef) (hL : L.PosSemidef)
    (hcap : ((1 / 10 : ℝ) • 1 - (C + S)).PosSemidef)
    (hnoise : ((t * Q) • 1 - (κ * t) • (S + L)).PosSemidef) :
    gaussianScore r (1 / (r + c)) (1 / (1 + z)) C S ((κ * t) • (S + L)) ≤
      phi (c / r) * (thresholdAt T hC).trace +
        phi z * (Fintype.card ι - (thresholdAt T hC).trace) -
        (t / 256) * (T * (((1 - thresholdAt T hC) * C).trace +
          (thresholdAt T hC * S).trace) + (C * S).trace + (C * L).trace) := by
  have hrp : 0 < r := by
    linarith only [hr, ht₁, mul_le_mul_of_nonneg_right hγ₁ ht.le]
  have hr₁ : r ≤ 1 := by
    linarith only [hr, mul_nonneg (show 0 ≤ γ by linarith only [hγ₀]) ht.le]
  exact smallSignal_score_le hrp hr₁ ht.le hκ hQ₀ hQ₁ (by norm_num) (le_refl _)
    hC hS hL hcap hnoise fun _ _ hx hxs hs =>
      LupinScalar.draft_dormant_le ht ht₁ hQ₀ hQ₁ hκ hγ₀ hγ₁ hr hT hT₁ hcT hzT hx hxs hs

end Networks.Lupin
