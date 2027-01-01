import Networks.HeatExperiment
import Networks.HeatClipLogDet
import Networks.HeatFaintReferenceKL

/-! A bounded reference covariance for the first sender. The price of
clipping is controlled by the excess of the joint covariance. -/

noncomputable section

namespace Networks.Heat

open CoreScore Matrix Letters.Channel Unitary
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {M H : Matrix (Fin n) (Fin n) ℝ}

private theorem incoming_logDet_le (hM : M.PosDef) (hH : H.PosDef)
    (hMH : (M - H).PosSemidef) :
    Real.log H.det ≤ Real.log M.det := by
  have ht := Lupin.logDet_tangent hM hH
  have htr := Lupin.trace_product_nonneg hM.inv.posSemidef hMH
  rw [mul_sub, trace_sub, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    trace_one] at htr
  linarith only [ht,htr]

private theorem incoming_trace_le (hH : (H - 1).PosSemidef) (hM : M.PosSemidef) :
    (H⁻¹ * M).trace ≤ M.trace := by
  have hu : H⁻¹ ≤ 1 := by
    simpa using HeatClip.inv_antitone PosDef.one (Matrix.le_iff.mpr hH)
  have ht := Lupin.trace_product_nonneg (Matrix.le_iff.mp hu) hM
  rwa [sub_mul, one_mul, trace_sub, sub_nonneg] at ht

theorem incoming_cap_norm (hM : M.PosSemidef) :
    ‖1 + spectralCap (1 / 10) hM‖ ≤ 2 := by
  have hc : ‖spectralCap (1 / 10) hM‖ ≤ 1 := by
    simp only [spectralCap, Lupin.spectralCap, conjStarAlgAut_apply, ← coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have hq : (0 : ℝ) ≤ 1 / 10 := by norm_num
    rw [Real.norm_of_nonneg (le_min (hM.eigenvalues_nonneg i) hq)]
    exact (min_le_right _ _).trans (by norm_num)
  have hi : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  exact (norm_add_le _ _).trans (by linarith only [hc,hi])

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T)

/-- Replacing the Gaussian of the same covariance by its capped version
costs at most half the discarded trace. -/
theorem Experiment.incoming_cap_price (j : V) :
    densityKL (mixtureDensity X.q (X.A j) 1)
      (gaussianDensity (1 + spectralCap (1 / 10) (X.hC j))) ≤ X.e j + X.w j / 2 := by
  let C := X.C j
  let Y := spectralCap (1 / 10) (X.hC j)
  have hY : Y.PosSemidef := spectralCap_posSemidef (by norm_num) _
  have hCY : (C - Y).PosSemidef := spectralCap_le _ _
  have hM : (1 + C).PosDef := PosDef.one.add_posSemidef (X.hC j)
  have hH : (1 + Y).PosDef := PosDef.one.add_posSemidef hY
  have hfull := heat_reference (X.A j) PosDef.one hM X.hq.1 X.hq.2 (X.A_centered j)
  have hcap := heat_reference (X.A j) PosDef.one hH X.hq.1 X.hq.2 (X.A_centered j)
  have hmono := incoming_logDet_le hM hH (by rwa [add_sub_add_left_eq_sub])
  have ht := incoming_trace_le (H := 1 + Y) (by rwa [add_sub_cancel_left]) hCY
  have hw : (C - Y).trace ≤ X.w j := by
    rw [show (C - Y).trace = spectralExcess (1 / 10) (X.hC j) from
      trace_sub_spectralCap _ _]
    exact spectralExcess_mono _ _ _ (by rw [add_sub_cancel_left]; exact X.hS j)
  change h0 (mixtureDensity X.q (X.A j) 1) = Real.log (1 + C).det +
    ((1+C)⁻¹ * (C + 1 - (1 + C))).trace - 2 * X.e j at hfull
  rw [add_comm C 1, sub_self, mul_zero, trace_zero, add_zero] at hfull
  rw [show covariance X.q (X.A j) + 1 - (1 + Y) = C - Y by
    change C + 1 - (1 + Y) = C - Y
    abel] at hcap
  change densityKL (mixtureDensity X.q (X.A j) 1) (gaussianDensity (1 + Y)) ≤ _
  linarith only [hcap,hfull,hmono,ht,hw]

end Networks.Heat
