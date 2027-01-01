import Networks.HeatSpectral

/-! The covariance cap minimizes the Gaussian reference cost of the weak observation. -/

noncomputable section

namespace Networks.Heat

open Matrix Unitary
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T R : Matrix ι ι ℝ} {s Q : ℝ}

theorem heatFaintReference_posDef (hT : T.PosSemidef) (hs : 0 ≤ s) (hQ : 0 ≤ Q) :
    (1 + s • spectralCap Q hT).PosDef :=
  PosDef.one.add_posSemidef ((spectralCap_posSemidef hQ hT).smul hs)

/-- The clipped observation covariance lies between unit noise and the
upper reference bound. -/
theorem heatFaintReference_bounds (hT : T.PosSemidef) (hs : 0 ≤ s) (hQ : 0 ≤ Q) :
    1 ≤ 1 + s • spectralCap Q hT ∧
      1 + s • spectralCap Q hT ≤ (1 + s * Q) • (1 : Matrix ι ι ℝ) := by
  have hlo : (s • spectralCap Q hT).PosSemidef := (spectralCap_posSemidef hQ hT).smul hs
  have hhi := (spectralCap_le_identity Q hT).smul hs
  rw [smul_sub, smul_smul] at hhi
  constructor
  · exact Matrix.le_iff.mpr (by simpa only [add_sub_cancel_left] using hlo)
  · apply Matrix.le_iff.mpr
    rw [add_smul, one_smul]
    convert hhi using 1
    abel

private theorem precision_lower_of_upper {a : ℝ} (ha : 0 < a) (hR : R.PosDef)
    (hRcap : R ≤ a • 1) : (R⁻¹ - a⁻¹ • 1).PosSemidef := by
  let F := CFC.sqrt R⁻¹
  have hF : Fᴴ = F := (CFC.sqrt_nonneg R⁻¹).posSemidef.isHermitian.eq
  have hFF : F * F = R⁻¹ := CFC.sqrt_mul_sqrt_self R⁻¹ hR.inv.posSemidef.nonneg
  have hFRF : F * R * F = 1 := by
    apply mul_eq_one_comm.mp
    rw [← mul_assoc, hFF, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne')]
  have h := (Matrix.le_iff.mp hRcap).conjTranspose_mul_mul_same F
  rw [hF, mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hFF, hFRF] at h
  have hscale := h.smul (inv_nonneg.mpr ha.le)
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at hscale

private theorem cap_precision_mul_excess (hT : T.PosSemidef) (hs : 0 ≤ s) (hQ : 0 ≤ Q) :
    ((1 + s • spectralCap Q hT)⁻¹ - (1+s*Q)⁻¹ • (1 : Matrix ι ι ℝ)) *
      (T - spectralCap Q hT) = 0 := by
  let e := conjStarAlgAut ℝ (Matrix ι ι ℝ) (star hT.isHermitian.eigenvectorUnitary)
  let t (i : ι) := hT.isHermitian.eigenvalues i
  let c (i : ι) := min (t i) Q
  let r (i : ι) := 1 + s * c i
  have hr (i : ι) : 0 < r i := by
    change 0 < 1 + s * c i
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hs (le_min (hT.eigenvalues_nonneg i) hQ))
  have hT' : e T = diagonal t := by
    simpa [e, t, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hT.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hc : e (spectralCap Q hT) = diagonal c := spectralCap_diag Q hT
  have hR : e (1 + s • spectralCap Q hT) = diagonal r := by
    rw [map_add, map_one, map_smul, hc, ← diagonal_smul, ← diagonal_one, diagonal_add]
    rfl
  have hInv : e ((1 + s • spectralCap Q hT)⁻¹) = diagonal (fun i => (r i)⁻¹) := by
    have hpd := heatFaintReference_posDef hT hs hQ
    have hunit := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
    have h : e ((1 + s • spectralCap Q hT)⁻¹) * diagonal r = 1 := by
      rw [← hR, ← map_mul, nonsing_inv_mul _ hunit, map_one]
    rw [← inv_eq_left_inv h]
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hr i).ne'
  apply e.injective
  change e (_ * _) = e 0
  rw [map_mul e, map_sub e, map_sub e, map_zero e, map_smul e, map_one e, hInv, hT', hc,
    ← diagonal_one, ← diagonal_smul, diagonal_sub, diagonal_sub, diagonal_mul_diagonal,
    ← diagonal_zero]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  change ((r i)⁻¹ - (1 + s * Q)⁻¹) * (t i - c i) = 0
  rcases le_total (t i) Q with hi | hi
  · simp [c, min_eq_left hi]
  · simp [r, c, min_eq_right hi]

/-- Clipping the input eigenvalues minimizes the Gaussian reference cost of
the weak observation over all positive definite references below the cap. -/
theorem heatFaintReference_min (hT : T.PosSemidef) (hs : 0 ≤ s) (hQ : 0 ≤ Q)
    (hR : R.PosDef) (hRcap : R ≤ (1+s*Q) • (1 : Matrix ι ι ℝ)) :
    Real.log (1+s • spectralCap Q hT).det +
        ((1+s • spectralCap Q hT)⁻¹ * (1+s • T)).trace ≤
      Real.log R.det + (R⁻¹ * (1+s • T)).trace := by
  let B := 1+s • spectralCap Q hT
  let E := T - spectralCap Q hT
  have hB : B.PosDef := heatFaintReference_posDef hT hs hQ
  have hE : E.PosSemidef := spectralCap_le Q hT
  have ha : 0 < 1+s*Q := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs hQ)
  have hP := precision_lower_of_upper ha hR hRcap
  have hAnn : (B⁻¹ - (1+s*Q)⁻¹ • (1 : Matrix ι ι ℝ)) * E = 0 :=
    cap_precision_mul_excess hT hs hQ
  have hEtrace := Lupin.trace_product_nonneg hP hE
  rw [sub_mul, trace_sub] at hEtrace
  have hAnnTrace := congrArg Matrix.trace hAnn
  rw [sub_mul, trace_sub, trace_zero, sub_eq_zero] at hAnnTrace
  have htrace : (B⁻¹ * E).trace ≤ (R⁻¹ * E).trace :=
    hAnnTrace.trans_le (sub_nonneg.mp hEtrace)
  have htan := Lupin.logDet_tangent hB.inv hR.inv
  have hi : B⁻¹⁻¹ = B := nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  simp only [hi, det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv,
    trace_mul_comm B R⁻¹] at htan
  have hI : (B⁻¹ * B).trace = Fintype.card ι := by
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), trace_one]
  have hsplit : 1+s • T = B + s • E := by
    dsimp only [B, E]
    rw [smul_sub]
    abel
  change Real.log B.det + (B⁻¹ * (1+s • T)).trace ≤ _
  rw [hsplit, mul_add B⁻¹ B (s • E), mul_add R⁻¹ B (s • E)]
  simp only [trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul, hI]
  linarith only [htan, mul_le_mul_of_nonneg_left htrace hs]

/-- The same comparison in the normalization of the entropy-reference identity. -/
theorem heatFaintReference_residual_min (hT : T.PosSemidef) (hs : 0 ≤ s) (hQ : 0 ≤ Q)
    (hR : R.PosDef) (hRcap : R ≤ (1 + s * Q) • (1 : Matrix ι ι ℝ)) :
    let B := 1 + s • spectralCap Q hT
    Real.log B.det + (B⁻¹ * (1 + s • T - B)).trace ≤
      Real.log R.det + (R⁻¹ * (1 + s • T - R)).trace := by
  intro B
  have hB := heatFaintReference_posDef hT hs hQ
  have hI : (B⁻¹ * B).trace = Fintype.card ι := by
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), trace_one]
  have hIR : (R⁻¹ * R).trace = Fintype.card ι := by
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne'), trace_one]
  simp only [mul_sub, trace_sub, hI, hIR]
  linarith only [heatFaintReference_min hT hs hQ hR hRcap]

end Networks.Heat
