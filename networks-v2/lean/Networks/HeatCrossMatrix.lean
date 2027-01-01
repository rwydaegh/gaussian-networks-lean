import Networks.HeatCovariance
import Networks.LupinMatrix

/-! Projected matrix energies in the heat comparison. -/

noncomputable section

open Letters.Channel Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Networks.Heat

section Resolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C S E : Matrix ι ι ℝ}

omit [Fintype ι] in
theorem cross_shift_posDef (s : ℝ) (hs : 0 < s) (hC : C.PosSemidef) :
    (s • (1 : Matrix ι ι ℝ) + C).PosDef :=
  (Matrix.PosDef.one.smul hs).add_posSemidef hC

private theorem cross_matrix_inner_nonneg (hC : C.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, C.toEuclideanLin v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm]
  change 0 ≤ WithLp.ofLp v ⬝ᵥ (C *ᵥ WithLp.ofLp v)
  simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg (WithLp.ofLp v)

theorem cross_resolvent_norm_le {s : ℝ} (hs : 0 < s) (hC : C.PosSemidef) :
    ‖(s • (1 : Matrix ι ι ℝ) + C)⁻¹‖ ≤ s⁻¹ := by
  let A : Matrix ι ι ℝ := s • 1 + C
  let R := A⁻¹
  have ha := cross_shift_posDef s hs hC
  have hAR : A * R = 1 := A.mul_nonsing_inv ha.det_pos.ne'.isUnit
  change ‖R‖ ≤ s⁻¹
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le)
  intro v
  let x := R.toEuclideanLin v
  change ‖x‖ ≤ s⁻¹ * ‖v‖
  have ha_v : A.toEuclideanLin x = v := by
    change (A.toEuclideanLin ∘ₗ R.toEuclideanLin) v = v
    rw [← toLpLin_mul_same, hAR, toLpLin_one, LinearMap.id_apply]
  have hAx : A.toEuclideanLin x = s • x + C.toEuclideanLin x := by simp [A]
  have hInner := real_inner_le_norm x v
  rw [← ha_v, hAx, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← hAx, ha_v] at hInner
  have hquad := cross_matrix_inner_nonneg hC x
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    positivity
  have hh : s * ‖x‖ ≤ ‖v‖ := by
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
    nlinarith only [hquad, hInner]
  calc
    ‖x‖ = s⁻¹ * (s * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hs.le)

theorem cross_resolvent_commute {s : ℝ} (hs : 0 < s) (hC : C.PosSemidef)
    (hCE : Commute C E) : Commute (s • (1 : Matrix ι ι ℝ) + C)⁻¹ E := by
  let B : Matrix ι ι ℝ := s • 1 + C
  have hb := cross_shift_posDef s hs hC
  have hbe : Commute B E := by
    show (s • (1 : Matrix ι ι ℝ) + C) * E = E * (s • (1 : Matrix ι ι ℝ) + C)
    rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hCE.eq]
  let b := hb.isUnit.unit
  have hbi : (↑b : Matrix ι ι ℝ) = B := hb.isUnit.unit_spec
  have h := Commute.units_inv_left (u := b)
    (show Commute (↑b : Matrix ι ι ℝ) E by simpa only [hbi] using hbe)
  simpa only [Matrix.coe_units_inv, hbi] using h

omit [DecidableEq ι] in
/-- Compressing on a projection turns its two occurrences into one inside the trace. -/
theorem cross_trace_compress {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hE : E.IsHermitian)
    (hEE : E * E = E) :
    ((M * E)ᴴ * S * (M * E)).trace = (E * (M * S * M)).trace := by
  rw [conjTranspose_mul, hM.eq, hE.eq]
  calc
    _ = ((E * (M * S * M)) * E).trace := by
      congr 1
      simp only [mul_assoc]
    _ = _ := by rw [trace_mul_comm, ← mul_assoc, hEE]

private theorem weighted_resolvent_le (hC : C.PosSemidef) (hS : S.PosSemidef) :
    (1 + C + S)⁻¹ * S * (1 + C + S)⁻¹ ≤ (1 + C)⁻¹ * S * (1 + C)⁻¹ := by
  let A : Matrix ι ι ℝ := 1 + C
  let B : Matrix ι ι ℝ := A + S
  let R := A⁻¹
  let M := B⁻¹
  let D := R - M
  have ha : A.PosDef := PosDef.one.add_posSemidef hC
  have hb : B.PosDef := ha.add_posSemidef hS
  have har : A * R = 1 := A.mul_nonsing_inv ha.det_pos.ne'.isUnit
  have hra : R * A = 1 := A.nonsing_inv_mul ha.det_pos.ne'.isUnit
  have hbm : B * M = 1 := B.mul_nonsing_inv hb.det_pos.ne'.isUnit
  have hmb : M * B = 1 := B.nonsing_inv_mul hb.det_pos.ne'.isUnit
  have hBA : B - A = S := by simp [B]
  have hrd : R * S * M = D := by
    rw [← hBA, mul_sub, sub_mul, mul_assoc R B M, hbm, hra, mul_one, one_mul]
  have hmd : M * S * R = D := by
    rw [← hBA, mul_sub, sub_mul, hmb, mul_assoc M A R, har, one_mul, mul_one]
  have hD : D.IsHermitian := ha.inv.isHermitian.sub hb.inv.isHermitian
  have hdSD : (D * S * D).PosSemidef := by
    simpa only [hD.eq, mul_assoc] using hS.conjTranspose_mul_mul_same D
  have hmH : M.IsHermitian := hb.inv.isHermitian
  have hMSRSM : (M * S * R * S * M).PosSemidef := by
    simpa only [conjTranspose_mul, hmH.eq, hS.isHermitian.eq, mul_assoc]
      using ha.inv.posSemidef.conjTranspose_mul_mul_same (S * M)
  have heq : R * S * R - M * S * M = D * S * D + (M * S * R * S * M) +
      (M * S * R * S * M) := calc
    _ = D * S * D + D * S * M + M * S * D := by
      dsimp only [D]
      noncomm_ring
    _ = _ := by
      have hleft : D * S * M = M * S * R * S * M := by rw [← hmd]
      have hright : M * S * D = M * S * R * S * M := by
        rw [← hrd]
        simp only [mul_assoc]
      rw [hleft, hright]
  show (R * S * R - M * S * M).PosSemidef
  rw [heq]
  exact (hdSD.add hMSRSM).add hMSRSM

/-- The weighted compression for the direct Gaussian reference, with no bound on
the eigenvalues of either input covariance. -/
theorem cross_direct_trace_le (hC : C.PosSemidef) (hS : S.PosSemidef)
    (hE : E.PosSemidef) (hEE : E * E = E) (hCE : Commute C E) :
    let M := (1 + C + S)⁻¹
    ((M * E)ᴴ * S * (M * E)).trace ≤ (E * S).trace := by
  let R := (1 + C)⁻¹
  let M := (1 + C + S)⁻¹
  have hR : R.PosSemidef := (PosSemidef.one.add hC).inv
  have hM : M.PosSemidef := ((PosSemidef.one.add hC).add hS).inv
  have hrE : Commute R E := by
    simpa [R] using cross_resolvent_commute (s := 1) zero_lt_one hC hCE
  have hr2 : (1 - R * R).PosSemidef := by
    let A : Matrix ι ι ℝ := 1 + C
    have ha : A.PosDef := PosDef.one.add_posSemidef hC
    have har : A * R = 1 := A.mul_nonsing_inv ha.det_pos.ne'.isUnit
    have hra : R * A = 1 := A.nonsing_inv_mul ha.det_pos.ne'.isUnit
    have hC2 : (C * C).PosSemidef := by
      simpa only [hC.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self C
    have hA2eq : A * A - 1 = C + C + C * C := by
      dsimp only [A]
      noncomm_ring
    have hA2 : (A * A - 1).PosSemidef := by
      rw [hA2eq]
      exact (hC.add hC).add hC2
    have h := hA2.conjTranspose_mul_mul_same R
    rw [hR.isHermitian.eq, mul_sub, sub_mul, mul_one, ← mul_assoc R A A, hra, one_mul, har] at h
    exact h
  have hrSR : (R * S * R).PosSemidef := by
    simpa only [hR.isHermitian.eq, mul_assoc] using hS.conjTranspose_mul_mul_same R
  change ((M * E)ᴴ * S * (M * E)).trace ≤ (E * S).trace
  rw [cross_trace_compress hM.isHermitian hE.isHermitian hEE]
  refine (Networks.Lupin.trace_product_mono hE hrSR (sub_self E ▸ PosSemidef.zero)
    (weighted_resolvent_le hC hS)).trans ?_
  have heq : (E * (R * S * R)).trace = (E * (R * R * S)).trace := calc
    _ = ((E * R * S) * R).trace := by congr 1; simp only [mul_assoc]
    _ = _ := by rw [trace_mul_comm, ← mul_assoc R (E * R) S, ← mul_assoc R E R, hrE.eq]
                simp only [mul_assoc]
  rw [heq]
  have hd := hr2.mul_mul_conjTranspose_same E
  rw [hE.isHermitian.eq, mul_sub, mul_one, sub_mul, hEE] at hd
  have hcomm : E * (R * R) * E = E * (R * R) := calc
    _ = E * (R * (R * E)) := by simp only [mul_assoc]
    _ = _ := by
      rw [hrE.eq, ← mul_assoc R E R, hrE.eq]
      simp only [mul_assoc]
      rw [← mul_assoc E E, hEE]
  rw [hcomm] at hd
  have hr2psd : (R * R).PosSemidef := by
    simpa only [hR.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self R
  have hleft : (E * (R * R)).PosSemidef := by
    have := hr2psd.mul_mul_conjTranspose_same E
    rwa [hE.isHermitian.eq, hcomm] at this
  simpa only [mul_assoc] using Networks.Lupin.trace_product_mono hleft hS hd
    (sub_self S ▸ PosSemidef.zero)

omit [Fintype ι] [DecidableEq ι] in
/-- The lower covariance comparison bounds the direct word by twice the
interference covariance when the comparison factor is at least one half. -/
theorem cross_direct_covariance_le_twice {T T₀ : Matrix ι ι ℝ} {κ : ℝ}
    (hS : S.PosSemidef) (hS₀ : (T₀ - S).PosSemidef)
    (hcomp : (T - κ • T₀).PosSemidef) (hκ : 1 / 2 ≤ κ) :
    ((2 : ℝ) • T - S).PosSemidef := by
  have hκ₀ : 0 ≤ κ := by linarith
  have hcomp' : (T - κ • S).PosSemidef := by
    convert hcomp.add (hS₀.smul hκ₀) using 1
    rw [smul_sub]
    abel
  have hκ₂ : 0 ≤ 2 * κ - 1 := by linarith
  convert (hcomp'.smul (by norm_num : (0 : ℝ) ≤ 2)).add (hS.smul hκ₂) using 1
  simp only [smul_sub, smul_smul, sub_smul, one_smul]
  abel

end Resolvent

section FiniteEnergy

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- A linear image of a centered finite signal has power equal to the compressed
covariance trace. -/
theorem cross_power_toEuclideanLin (p : Ω → ℝ) (X : Ω → Space n)
    (hX : mean p X = 0) (U : Matrix (Fin n) (Fin n) ℝ) :
    power p (fun ω => U.toEuclideanLin (X ω)) =
      (U * covariance p X * Uᴴ).trace := by
  have hc ω : center p X ω = X ω := by simp [center, hX]
  have hdiag i : (U * covariance p X * Uᴴ) i i =
      U i ⬝ᵥ (covariance p X *ᵥ U i) := by
    rw [mul_assoc, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
  simp only [Matrix.trace, Matrix.diag, hdiag, covariance_quad, hc, power,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply,
    Matrix.mulVec, component, Finset.mul_sum]
  exact Finset.sum_comm

theorem cross_complementary_power (p : Ω → ℝ) (X : Ω → Space n)
    (hX : mean p X = 0) {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) (hEE : E * E = E) :
    power p (fun ω => X ω - E.toEuclideanLin (X ω)) =
      ((1 - E) * covariance p X).trace := by
  have hcomp (v : Space n) : (1 - E).toEuclideanLin v = v - E.toEuclideanLin v := by
    simp
  have hH : (1 - E).IsHermitian := Matrix.isHermitian_one.sub hE
  have hP : (1 - E) * (1 - E) = 1 - E := by
    simp [mul_sub, sub_mul, hEE]
  simp_rw [← hcomp]
  rw [cross_power_toEuclideanLin p X hX, hH.eq, trace_mul_comm,
    ← mul_assoc, hP]

theorem cross_projected_power (p : Ω → ℝ) (X : Ω → Space n)
    (hX : mean p X = 0) {E M : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) (hM : M.IsHermitian) :
    power p (fun ω => E.toEuclideanLin (M.toEuclideanLin (X ω))) =
      ((M * E)ᴴ * covariance p X * (M * E)).trace := by
  have happly (v : Space n) :
      (E * M).toEuclideanLin v = E.toEuclideanLin (M.toEuclideanLin v) := by simp
  simp_rw [← happly]
  rw [cross_power_toEuclideanLin p X hX, conjTranspose_mul, conjTranspose_mul, hE.eq, hM.eq]

end FiniteEnergy
end Networks.Heat
