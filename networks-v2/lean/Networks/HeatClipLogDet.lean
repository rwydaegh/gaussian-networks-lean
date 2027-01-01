import Networks.LupinMatrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Log determinant estimates for covariance clipping

The matrix order bounds the derivative in the trace pairing with the positive
and negative parts of a covariance change. The two parts need not commute.
-/

noncomputable section

namespace Networks.HeatClip

open Matrix Set
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C C' S R Z Z' H D : Matrix ι ι ℝ}
variable {r α β ε : ℝ}

private theorem hasDerivAt_det_identity (D : Matrix ι ι ℝ) :
    HasDerivAt (fun y : ℝ => (1 + y • D).det) D.trace 0 := by
  let p := (1 + (Polynomial.X : Polynomial ℝ) • D.map Polynomial.C).det
  have hp := p.hasDerivAt 0
  have he (y : ℝ) : p.eval y = (1 + y • D).det := by
    change (Polynomial.evalRingHom y) p = _
    simp only [p, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> exact mul_comm _ _
  simpa only [he, p, derivative_det_one_add_X_smul] using hp

/-- Jacobi's formula on an affine real matrix path through a positive definite point. -/
theorem hasDerivAt_logDet_affine (x : ℝ) (h : (C + x • D).PosDef) :
    HasDerivAt (fun y : ℝ => Real.log (C + y • D).det)
      ((C + x • D)⁻¹ * D).trace x := by
  let M := C + x • D
  let V := M⁻¹ * D
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr h.det_pos.ne'
  have hfactor (y : ℝ) : C + y • D = M * (1 + (y - x) • V) := by
    rw [mul_add, mul_one, Matrix.mul_smul]
    change C + y • D = M + (y - x) • (M * (M⁻¹ * D))
    rw [← mul_assoc, mul_nonsing_inv _ hM, one_mul, sub_smul]
    dsimp only [M]
    abel
  have hshift : HasDerivAt (fun y : ℝ => y - x) 1 x :=
    (hasDerivAt_id x).sub_const x
  have hp : HasDerivAt (fun y : ℝ => (1 + (y - x) • V).det) V.trace x := by
    have hp₀ : HasDerivAt (fun y : ℝ => (1 + y • V).det) V.trace (x - x) := by
      rw [sub_self]
      exact hasDerivAt_det_identity V
    simpa only [mul_one, Function.comp_def] using hp₀.comp (h := fun y : ℝ => y - x) x hshift
  have he : HasDerivAt (fun y : ℝ => (C + y • D).det) (M.det * V.trace) x := by
    simpa only [hfactor, det_mul] using hp.const_mul M.det
  have hn : M.det ≠ 0 := h.det_pos.ne'
  have hl := (Real.hasDerivAt_log hn).comp x he
  simpa only [Function.comp_def, ← mul_assoc, inv_mul_cancel₀ hn, one_mul, V, M] using hl

omit [Fintype ι] [DecidableEq ι] in
private theorem pd_of_ge (hA : A.PosDef) (hAB : A ≤ B) : B.PosDef := by
  have he : A + (B - A) = B := by abel
  exact he ▸ hA.add_posSemidef (Matrix.le_iff.mp hAB)

theorem inv_antitone (hA : A.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hB := pd_of_ge hA hAB
  have hAI : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hBI : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hD : (A⁻¹ - B⁻¹).IsHermitian := hA.inv.isHermitian.sub hB.inv.isHermitian
  have h₁ := (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same B⁻¹
  have h₂ := hA.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹)
  have he : B⁻¹ * (B - A) * B⁻¹ + (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) =
      A⁻¹ - B⁻¹ := by
    simp only [mul_sub, sub_mul, nonsing_inv_mul _ hBI, nonsing_inv_mul _ hAI, one_mul]
    rw [mul_assoc B⁻¹ A A⁻¹, mul_nonsing_inv _ hAI, mul_one]
    abel
  rw [hB.inv.isHermitian.eq] at h₁
  rw [hD.eq] at h₂
  exact Matrix.le_iff.mpr (he ▸ h₁.add h₂)

theorem inv_smul_pos (hA : A.PosDef) {a : ℝ} (ha : 0 < a) :
    (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
  apply inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]

omit [Fintype ι] [DecidableEq ι] in
private theorem smul_order {a b : ℝ} (h : a ≤ b) (hA : A.PosSemidef) :
    a • A ≤ b • A := by
  exact le_iff.mpr (sub_smul b a A ▸ hA.smul (sub_nonneg.mpr h))

omit [Fintype ι] [DecidableEq ι] in
private theorem psd_affine (hA : A.PosSemidef) (hB : B.PosSemidef)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (A + x • (B - A)).PosSemidef := by
  have he : A + x • (B - A) = (1 - x) • A + x • B := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  exact he ▸ (hA.smul (sub_nonneg.mpr hx.2)).add (hB.smul hx.1)

private theorem trace_pairing_le (hAB : A ≤ B) (hH : H.PosSemidef) :
    (A * H).trace ≤ (B * H).trace := by
  have hn := Lupin.trace_product_nonneg (Matrix.le_iff.mp hAB) hH
  rwa [sub_mul, trace_sub, sub_nonneg] at hn

private theorem trace_split_bound {k : ℝ} (hHlo : -(k • (1 : Matrix ι ι ℝ)) ≤ H)
    (hHhi : H ≤ k • (1 : Matrix ι ι ℝ)) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hd : D = A - B) :
    |(H * D).trace| ≤ k * (A.trace + B.trace) := by
  have ha₁ := trace_pairing_le hHlo hA
  have ha₂ := trace_pairing_le hHhi hA
  have hb₁ := trace_pairing_le hHlo hB
  have hb₂ := trace_pairing_le hHhi hB
  simp only [neg_mul, Matrix.smul_mul, one_mul, trace_neg, trace_smul, smul_eq_mul] at ha₁ ha₂ hb₁ hb₂
  rw [hd, mul_sub, trace_sub, abs_le, mul_add]
  constructor <;> linarith

private theorem unit_interval_mvt {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (g x) x) :
    ∃ x ∈ Icc (0 : ℝ) 1, f 1 - f 0 = g x := by
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hc
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨x, Ioo_subset_Icc_self hx, by simpa using he.symm⟩

private theorem residual_gradient (he₀ : 0 ≤ ε) (he₁ : ε < 1)
    (hlo : (1 - ε) • (1 : Matrix ι ι ℝ) ≤ R)
    (hhi : R ≤ (1 + ε) • (1 : Matrix ι ι ℝ)) (hC : C.PosSemidef) :
    -((ε / (1 - ε)) • (1 : Matrix ι ι ℝ)) ≤ (C + R)⁻¹ - (1 + C)⁻¹ ∧
      (C + R)⁻¹ - (1 + C)⁻¹ ≤ (ε / (1 - ε)) • (1 : Matrix ι ι ℝ) := by
  have hminus : 0 < 1 - ε := sub_pos.mpr he₁
  have hplus : 0 < 1 + ε := by linarith
  have hp : (1 + C).PosDef := PosDef.one.add_posSemidef hC
  have hClo : (1 - ε) • (1 + C) ≤ C + R := by
    rw [smul_add, add_comm C R]
    exact add_le_add hlo (by simpa using smul_order (show 1 - ε ≤ 1 by linarith) hC)
  have hChi : C + R ≤ (1 + ε) • (1 + C) := by
    rw [smul_add, add_comm C R]
    exact add_le_add hhi (by simpa using smul_order (show 1 ≤ 1 + ε by linarith) hC)
  have hInvlo := inv_antitone (hp.smul hminus) hClo
  have hInvhi := inv_antitone (pd_of_ge (hp.smul hminus) hClo) hChi
  rw [inv_smul_pos hp hminus] at hInvlo
  rw [inv_smul_pos hp hplus] at hInvhi
  have hInv1 : (1 + C)⁻¹ ≤ (1 : Matrix ι ι ℝ) := by
    simpa using inv_antitone PosDef.one (le_iff.mpr (by simpa using hC) : 1 ≤ 1 + C)
  have hInvP := hp.inv.posSemidef
  have hk : 0 ≤ ε / (1 - ε) := div_nonneg he₀ hminus.le
  have hk' : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by
    field_simp [hminus.ne']
    ring
  have hk'' : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
    field_simp [hplus.ne']
    ring
  have hdiff : 1 - (1 + ε)⁻¹ ≤ ε / (1 - ε) := by
    rw [hk'']
    exact div_le_div_of_nonneg_left he₀ hminus (by linarith)
  constructor
  · rw [← neg_le_neg_iff, neg_neg, neg_sub]
    calc
      _ ≤ (1 + C)⁻¹ - (1 + ε)⁻¹ • (1 + C)⁻¹ := sub_le_sub_left hInvhi _
      _ = (1 - (1 + ε)⁻¹) • (1 + C)⁻¹ := by rw [sub_smul, one_smul]
      _ ≤ (ε / (1 - ε)) • (1 + C)⁻¹ := smul_order hdiff hInvP
      _ ≤ _ := smul_le_smul_of_nonneg_left hInv1 hk
  · calc
      _ ≤ (1 - ε)⁻¹ • (1 + C)⁻¹ - (1 + C)⁻¹ := sub_le_sub_right hInvlo _
      _ = (ε / (1 - ε)) • (1 + C)⁻¹ := by rw [← hk', sub_smul, one_smul]
      _ ≤ _ := smul_le_smul_of_nonneg_left hInv1 hk

/-- Change in the residual at fixed noise, measured against a PSD splitting. -/
theorem residual_move (he₀ : 0 ≤ ε) (he₁ : ε < 1)
    (hlo : (1 - ε) • (1 : Matrix ι ι ℝ) ≤ R)
    (hhi : R ≤ (1 + ε) • (1 : Matrix ι ι ℝ))
    (hC : C.PosSemidef) (hC' : C'.PosSemidef)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hd : C - C' = A - B) :
    |(Real.log (C + R).det - Real.log (1 + C).det) -
      (Real.log (C' + R).det - Real.log (1 + C').det)| ≤
        (ε / (1 - ε)) * (A.trace + B.trace) := by
  let D := C - C'
  let X (x : ℝ) := C' + x • D
  let f : ℝ → ℝ := (fun x => Real.log (X x + R).det) - (fun x => Real.log (1 + X x).det)
  let g (x : ℝ) := (((X x + R)⁻¹ - (1 + X x)⁻¹) * D).trace
  have hR := pd_of_ge (PosDef.one.smul (sub_pos.mpr he₁)) hlo
  have hX (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (X x).PosSemidef := psd_affine hC' hC hx
  have hf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt f (g x) x := by
    have hp : (C' + R + x • D).PosDef := by
      simpa only [X, add_right_comm C' R] using PosDef.posSemidef_add (hX x hx) hR
    have hq : (1 + C' + x • D).PosDef := by
      simpa only [X, add_assoc] using PosDef.one.add_posSemidef (hX x hx)
    have hdiff := (hasDerivAt_logDet_affine x hp).sub (hasDerivAt_logDet_affine x hq)
    simpa only [f, g, X, Pi.sub_apply, sub_mul, trace_sub, add_right_comm C' R, add_assoc] using hdiff
  obtain ⟨x, hx, he⟩ := unit_interval_mvt hf
  have hg := residual_gradient he₀ he₁ hlo hhi (hX x hx)
  have ht := trace_split_bound hg.1 hg.2 hA hB hd
  change |g x| ≤ _ at ht
  rw [← he] at ht
  simpa only [f, Pi.sub_apply, X, D, zero_smul, add_zero, one_smul, add_sub_cancel] using ht

private theorem noise_gradient (hr : 0 < r) (hC : C.PosSemidef) (hZ : Z.PosSemidef) :
    -(r⁻¹ • (1 : Matrix ι ι ℝ)) ≤ (r • 1 + C + Z)⁻¹ - (r • 1 + Z)⁻¹ ∧
      (r • 1 + C + Z)⁻¹ - (r • 1 + Z)⁻¹ ≤ 0 := by
  have hI : (1 : Matrix ι ι ℝ).PosDef := PosDef.one
  have hbase : (r • (1 : Matrix ι ι ℝ)).PosDef := hI.smul hr
  have hn := hbase.add_posSemidef hZ
  have hnc := (hbase.add_posSemidef hC).add_posSemidef hZ
  have hle : r • (1 : Matrix ι ι ℝ) ≤ r • 1 + C :=
    (le_add_iff_nonneg_right _).mpr hC.nonneg
  have hInv := inv_antitone hn (add_le_add hle (le_refl Z))
  have hle₀ : r • (1 : Matrix ι ι ℝ) ≤ r • 1 + Z :=
    (le_add_iff_nonneg_right _).mpr hZ.nonneg
  have hInv₀ := inv_antitone hbase hle₀
  rw [inv_smul_pos hI hr, inv_one] at hInv₀
  refine ⟨?_, sub_nonpos.mpr hInv⟩
  rw [← neg_le_neg_iff, neg_neg, neg_sub]
  exact (sub_le_self _ hnc.inv.posSemidef.nonneg).trans hInv₀

private theorem noise_mvt (hr : 0 < r) (hC : C.PosSemidef)
    (hZ : Z.PosSemidef) (hZ' : Z'.PosSemidef) :
    ∃ X : Matrix ι ι ℝ, X.PosSemidef ∧
      Lupin.gaussianScore r α β C S Z - Lupin.gaussianScore r α β C S Z' =
        (((r • 1 + C + X)⁻¹ - (r • 1 + X)⁻¹) * (Z - Z')).trace := by
  let D := Z - Z'
  let X (x : ℝ) := Z' + x • D
  let f (x : ℝ) := Lupin.gaussianScore r α β C S (X x)
  let g (x : ℝ) := (((r • 1 + C + X x)⁻¹ - (r • 1 + X x)⁻¹) * D).trace
  have hX (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (X x).PosSemidef := psd_affine hZ' hZ hx
  have hf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt f (g x) x := by
    have hp : (r • 1 + C + Z' + x • D).PosDef := by
      simpa only [X, add_assoc] using ((PosDef.one.smul hr).add_posSemidef hC).add_posSemidef (hX x hx)
    have hq : (r • 1 + Z' + x • D).PosDef := by
      simpa only [X, add_assoc] using (PosDef.one.smul hr).add_posSemidef (hX x hx)
    have hd := (hasDerivAt_logDet_affine x hp).sub (hasDerivAt_logDet_affine x hq)
    have hd := (((hd.add_const (Real.log (1 + C + S).det)).sub_const
      (Real.log (1 + C).det)).sub_const (α * C.trace)).sub_const (β * S.trace)
    simpa only [f, g, X, Lupin.gaussianScore, Pi.sub_apply, sub_mul, trace_sub, add_assoc] using hd
  obtain ⟨x, hx, he⟩ := unit_interval_mvt hf
  exact ⟨X x, hX x hx, by
    simpa only [f, g, X, D, zero_smul, add_zero, one_smul, add_sub_cancel] using he⟩

/-- Increasing the added noise decreases the score. -/
theorem gaussianScore_noise_antitone (hr : 0 < r) (hC : C.PosSemidef)
    (hZ : Z.PosSemidef) (hZZ' : Z ≤ Z') :
    Lupin.gaussianScore r α β C S Z' ≤ Lupin.gaussianScore r α β C S Z := by
  obtain ⟨X, hX, he⟩ := noise_mvt (α := α) (β := β) (S := S) hr hC
    (hZ.nonneg.trans hZZ').posSemidef hZ
  have hg := (noise_gradient hr hC hX).2
  have ht := trace_pairing_le hg (Matrix.le_iff.mp hZZ')
  rw [zero_mul, trace_zero, ← he, sub_nonpos] at ht
  exact ht

/-- Score change from a PSD splitting of the scaled noise difference. -/
theorem gaussianScore_noise_move (hr : 0 < r) (hC : C.PosSemidef)
    (hZ : Z.PosSemidef) (hZ' : Z'.PosSemidef)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hd : Z - Z' = A - B) :
    |Lupin.gaussianScore r α β C S Z - Lupin.gaussianScore r α β C S Z'| ≤
      r⁻¹ * (A.trace + B.trace) := by
  obtain ⟨X, hX, he⟩ := noise_mvt (α := α) (β := β) (S := S) hr hC hZ hZ'
  have hg := noise_gradient hr hC hX
  rw [he]
  exact trace_split_bound hg.1 (hg.2.trans ((PosSemidef.one.smul (inv_nonneg.mpr hr.le)).nonneg))
    hA hB hd

end Networks.HeatClip
