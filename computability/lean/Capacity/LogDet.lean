import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A dimension-uniform second-order bound for the real log determinant. -/

noncomputable section

open Matrix Unitary
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Capacity.LogDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_conj (V : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    ‖conjStarAlgAut ℝ _ V A‖ = ‖A‖ := by
  simp only [conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]

private lemma det_conj (V : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (conjStarAlgAut ℝ _ V A).det = A.det := by
  rw [conjStarAlgAut_apply, ← coe_star, det_mul, det_mul, mul_comm (V : Matrix ι ι ℝ).det,
    mul_assoc, ← det_mul, coe_mul_star_self, det_one, mul_one]

private lemma log_one_add_error {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have ht := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  norm_num [Finset.sum_range_one, sub_neg_eq_add, add_comm (-x), ← sub_eq_add_neg] at ht
  refine ht.trans ((div_le_iff₀ (by linarith : 0 < 1 - |x|)).2 ?_)
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * |x| by linarith)]

/-- The eigenvalue estimate for a perturbation of the identity. -/
private lemma log_det_one_add {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hr : ‖A‖ ≤ r) (hr' : r ≤ 1 / 2) :
    0 < (1 + A).det ∧ |Real.log (1 + A).det - A.trace| ≤ 2 * (Fintype.card ι : ℝ) * r ^ 2 := by
  let V := hA.eigenvectorUnitary
  let e := hA.eigenvalues
  have hspec : A = conjStarAlgAut ℝ _ V (diagonal e) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
  have hnorm : ‖e‖ ≤ r := by
    calc
      ‖e‖ = ‖diagonal e‖ := (l2_opNorm_diagonal _).symm
      _ = ‖A‖ := by rw [hspec, norm_conj]
      _ ≤ r := hr
  have hb (i : ι) : |e i| ≤ r :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg A).trans hr)).1 hnorm i
  have hpos (i : ι) : 0 < 1 + e i := by
    linarith [neg_abs_le (e i), hb i]
  have hdiag : (1 : Matrix ι ι ℝ) + diagonal e = diagonal (fun i => 1 + e i) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hdet : (1 + A).det = ∏ i, (1 + e i) := by
    rw [hspec, ← map_one (conjStarAlgAut ℝ _ V), ← map_add, hdiag, det_conj, det_diagonal]
  have htrace : A.trace = ∑ i, e i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.trace_eq_sum_eigenvalues
  refine ⟨hdet ▸ Finset.prod_pos (fun i _ => hpos i), ?_⟩
  rw [htrace, hdet, Real.log_prod (fun i _ => (hpos i).ne'), ← Finset.sum_sub_distrib]
  calc
    |∑ i, (Real.log (1 + e i) - e i)| ≤ ∑ i, |Real.log (1 + e i) - e i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : ι, 2 * r ^ 2 := Finset.sum_le_sum fun i _ =>
      (log_one_add_error ((hb i).trans hr')).trans (by
        rw [← sq_abs (e i)]
        gcongr
        exact hb i)
    _ = _ := by simp; ring

/-- A symmetric perturbation of operator norm at most one half admits a quadratic
log determinant remainder when the base matrix is at least the identity. -/
theorem log_det_expansion {U H : Matrix ι ι ℝ} (hU : (1 : Matrix ι ι ℝ) ≤ U)
    (hH : H.IsHermitian) (hsmall : ‖H‖ ≤ 1 / 2) :
    |Real.log (U + H).det - Real.log U.det - (U⁻¹ * H).trace|
      ≤ 2 * (Fintype.card ι : ℝ) * ‖H‖ ^ 2 := by
  have hUh : U.IsHermitian := ((PosSemidef.one (R := ℝ) (n := ι)).nonneg.trans hU).posSemidef.1
  let V := hUh.eigenvectorUnitary
  let e := hUh.eigenvalues
  let E := conjStarAlgAut ℝ (Matrix ι ι ℝ) V
  have hspec : U = E (diagonal e) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hUh.spectral_theorem
  have hdiag : diagonal e - (1 : Matrix ι ι ℝ) = diagonal (fun i => e i - 1) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hspectrum (i : ι) : 1 ≤ e i := by
    have h : (diagonal e - (1 : Matrix ι ι ℝ)).PosSemidef := by
      have hh : (E (diagonal e - 1)).PosSemidef := by rwa [map_sub, map_one, ← hspec]
      exact (Unitary.isUnit_coe (U := V)).posSemidef_star_right_conjugate_iff.mp (by simpa [E] using hh)
    exact sub_nonneg.mp (posSemidef_diagonal_iff.mp (hdiag ▸ h) i)
  have he (i : ι) : 0 < e i := zero_lt_one.trans_le (hspectrum i)
  let d : ι → ℝ := fun i => (Real.sqrt (e i))⁻¹
  let S := E (diagonal d)
  have hS : S.IsHermitian := by
    rw [isHermitian_iff_isSelfAdjoint]
    change star (E (diagonal d)) = E (diagonal d)
    rw [← map_star, (isHermitian_diagonal d).isSelfAdjoint.star_eq]
  have hS_norm : ‖S‖ ≤ 1 := by
    dsimp only [S, E]
    rw [norm_conj, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt (hspectrum i))
  have hSUS : S * U * S = 1 := by
    calc
      S * U * S = E (diagonal d * diagonal e * diagonal d) := by
        rw [map_mul, map_mul, ← hspec]
      _ = 1 := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        have hprod : (fun i => d i * e i * d i) = (fun _ : ι => (1 : ℝ)) := by
          funext i
          have hp := Real.sqrt_pos.2 (he i)
          have hs := Real.sq_sqrt (he i).le
          dsimp only [d]
          field_simp
          nlinarith
        rw [hprod, diagonal_one, map_one]
  have hcomm : Commute S U := by
    change S * U = U * S
    calc
      S * U = E (diagonal d * diagonal e) := by rw [map_mul, ← hspec]
      _ = E (diagonal e * diagonal d) := by simp [diagonal_mul_diagonal, mul_comm]
      _ = U * S := by rw [map_mul, ← hspec]
  have hinv : U⁻¹ = S * S := Matrix.inv_eq_right_inv (by
    rw [← mul_assoc, ← hcomm.eq, hSUS])
  let A := S * H * S
  have hA : A.IsHermitian := by
    change (S * H * S)ᴴ = S * H * S
    rw [conjTranspose_mul, conjTranspose_mul, hH.eq, hS.eq, mul_assoc]
  have hA_norm : ‖A‖ ≤ ‖H‖ := by
    calc
      ‖A‖ ≤ ‖S * H‖ * ‖S‖ := l2_opNorm_mul _ _
      _ ≤ (‖S‖ * ‖H‖) * ‖S‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (1 * ‖H‖) * 1 := by gcongr
      _ = ‖H‖ := by ring
  have hA_eq : 1 + A = S * (U + H) * S := by simp [A, mul_add, add_mul, hSUS]
  have hdet : (U + H).det = U.det * (1 + A).det := by
    have hone : S.det * U.det * S.det = 1 := by
      rw [← det_mul, ← det_mul, hSUS, det_one]
    calc
      (U + H).det = 1 * (U + H).det := (one_mul _).symm
      _ = U.det * (1 + A).det := by rw [← hone, hA_eq, det_mul, det_mul]; ring
  have hUdet : 0 < U.det := by
    rw [hspec, show E = conjStarAlgAut ℝ _ V from rfl, det_conj, det_diagonal]
    exact Finset.prod_pos fun i _ => he i
  have htrace : A.trace = (U⁻¹ * H).trace := by
    rw [hinv]
    exact trace_mul_cycle S H S
  obtain ⟨hAdet, hbound⟩ := log_det_one_add hA hA_norm hsmall
  rw [hdet, Real.log_mul hUdet.ne' hAdet.ne', ← htrace]
  simpa only [add_sub_cancel_left] using hbound

end Capacity.LogDet
