import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix
import Networks.HeatFlowData
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Time differentiation of a nondegenerate covariance matrix. -/

noncomputable section

namespace Networks.HeatFlow

open Matrix
open Letters.Channel Networks.Heat

variable {n : ℕ}

private def detRows : ContinuousMultilinearMap ℝ
    (fun _ : Fin n => Fin n → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

/-- Jacobi's formula along an arbitrary differentiable curve of invertible matrices. -/
theorem hasDerivAt_det {N : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {N' : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    (hN : HasDerivAt N N' u) (hdet : (N u).det ≠ 0) :
    HasDerivAt (fun t => (N t).det)
      ((N u).det * (N' * (N u)⁻¹).trace) u := by
  have hd := (detRows.hasFDerivAt (N u)).comp_hasDerivAt u hN
  change HasDerivAt (fun t => (N t).det)
    (detRows.linearDeriv (N u) N') u at hd
  convert hd using 1
  change (N u).det * (N' * (N u)⁻¹).trace =
    detRows.linearDeriv (fun i j => N u i j) (fun i j => N' i j)
  rw [ContinuousMultilinearMap.linearDeriv_apply, Matrix.trace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hrow : (∑ k, ((N' * (N u)⁻¹) i k) • (N u) k) = N' i := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change ((N' * (N u)⁻¹) * N u) i j = N' i j
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.mul_one]
  change (N u).det * (N' * (N u)⁻¹) i i =
    Matrix.det (Matrix.updateRow (N u) i (N' i))
  rw [← hrow, Matrix.det_updateRow_sum, smul_eq_mul, mul_comm]

/-- The derivative of the logarithmic volume term in the Gaussian density. -/
theorem hasDerivAt_log_det {N : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {N' : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    (hN : HasDerivAt N N' u) (hdet : (N u).det ≠ 0) :
    HasDerivAt (fun t => Real.log (N t).det)
      ((N' * (N u)⁻¹).trace) u := by
  convert (hasDerivAt_det hN hdet).log hdet using 1
  field_simp

open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating matrix inversion gives the usual two-sided inverse formula. -/
theorem hasDerivAt_matrix_inv {N : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {N' : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    (hN : HasDerivAt N N' u) (hdet : (N u).det ≠ 0) :
    HasDerivAt (fun t => (N t)⁻¹) (-(N u)⁻¹ * N' * (N u)⁻¹) u := by
  obtain ⟨v, hv⟩ := (N u).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) v
  rw [hv] at hi
  have h := hi.comp_hasDerivAt u hN
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    ({ toFun := fun A => A i j
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ).mkContinuous
        1 (by
          intro A
          change ‖A i j‖ ≤ 1 * ‖A‖
          simpa using Matrix.norm_apply_le_linfty_opNorm A i j)
  have he := ev.hasFDerivAt.comp_hasDerivAt u h
  have hev (A : Matrix (Fin n) (Fin n) ℝ) : ev A = A i j := rfl
  simp only [hev,
    Function.comp_def, ← Matrix.nonsing_inv_eq_ringInverse, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.coe_units_inv, hv] at he
  convert he using 1
  simp only [neg_mul]

/-- A fixed quadratic form is linear in its matrix argument. -/
theorem hasDerivAt_quadratic_matrix {N : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {N' : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    (hN : HasDerivAt N N' u) (x : Space n) :
    HasDerivAt (fun t => quadratic (N t) x) (quadratic N' x) u := by
  unfold quadratic Matrix.mulVec dotProduct
  apply HasDerivAt.fun_sum
  intro i hi
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j hj
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hN i) j).mul_const (x j))

/-- Time derivative of the Gaussian normalizing constant. -/
theorem hasDerivAt_gaussianNormalizer {N : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {N' : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    (hN : HasDerivAt N N' u) (hpos : 0 < (N u).det) :
    HasDerivAt (fun t => gaussianNormalizer (N t))
      (-(gaussianNormalizer (N u) * (N' * (N u)⁻¹).trace) / 2) u := by
  have hc : 0 < (2 * Real.pi) ^ n * (N u).det := mul_pos (by positivity) hpos
  have hs : Real.sqrt ((2 * Real.pi) ^ n * (N u).det) ≠ 0 :=
    (Real.sqrt_pos.mpr hc).ne'
  have hd := (((hasDerivAt_det hN hpos.ne').const_mul ((2 * Real.pi) ^ n)).sqrt
    hc.ne').inv hs
  change HasDerivAt (fun t => gaussianNormalizer (N t)) _ u at hd
  convert hd using 1
  unfold gaussianNormalizer
  field_simp [hs]
  rw [Real.sq_sqrt hc.le]

/-- A Gaussian's time derivative before expanding the covariance contraction. -/
theorem hasDerivAt_gaussianDensity {N : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {N' : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    (hN : HasDerivAt N N' u) (hpos : 0 < (N u).det) (x : Space n) :
    HasDerivAt (fun t => gaussianDensity (N t) x)
      (gaussianDensity (N u) x / 2 *
        (quadratic ((N u)⁻¹ * N' * (N u)⁻¹) x - (N' * (N u)⁻¹).trace)) u := by
  have hq := hasDerivAt_quadratic_matrix (hasDerivAt_matrix_inv hN hpos.ne') x
  have hq' : HasDerivAt (fun t => -(quadratic (N t)⁻¹ x) / 2)
      (quadratic ((N u)⁻¹ * N' * (N u)⁻¹) x / 2) u := by
    convert hq.neg.div_const 2 using 1
    simp only [quadratic, Matrix.neg_mulVec, dotProduct_neg,
      neg_neg, neg_mul]
  have h := (hasDerivAt_gaussianNormalizer hN hpos).mul hq'.exp
  change HasDerivAt (fun t => gaussianDensity (N t) x) _ u at h
  convert h using 1
  unfold gaussianDensity
  ring

private theorem covariance_contraction {H : CovMatrix n} (hH : H.PosDef)
    (V : CovMatrix n) (x : Space n) :
    quadratic (H⁻¹ * V * H⁻¹) x - (V * H⁻¹).trace =
      ∑ i, ∑ j, V i j *
        (componentScore H x i * componentScore H x j - H⁻¹ i j) := by
  have hQ : H⁻¹ᵀ = H⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.inv.isHermitian.eq
  have hq : quadratic (H⁻¹ * V * H⁻¹) x =
      ∑ i, ∑ j, V i j * componentScore H x i * componentScore H x j := by
    have hvec : (fun i => x i) ᵥ* H⁻¹ = H⁻¹ *ᵥ (fun i => x i) := by
      conv_lhs => rw [← hQ]
      exact Matrix.vecMul_transpose _ _
    unfold quadratic
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      hvec, ← Matrix.mulVec_mulVec]
    change (∑ i, componentScore H x i * ∑ j, V i j * componentScore H x j) = _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hij : H⁻¹ j i = H⁻¹ i j := congrFun (congrFun hQ i) j
  rw [hij]
  ring

/-- The anisotropic heat equation for a finite Gaussian mixture. The matrix
curve needs to be positive definite only at the time where it is differentiated. -/
theorem hasDerivAt_mixtureDensity {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (X : Ω → Space n)
    {N : ℝ → CovMatrix n} {N' : CovMatrix n} {u : ℝ}
    (hN : HasDerivAt N N' u) (hpos : (N u).PosDef) (y : Space n) :
    HasDerivAt (fun t => mixtureDensity p X (N t) y)
      ((∑ i, ∑ j, N' i j * pdfHessian p X (N u) y i j) / 2) u := by
  have hd : HasDerivAt (fun t => mixtureDensity p X (N t) y)
      (∑ ω, p ω * (gaussianDensity (N u) (y - X ω) / 2 *
        (quadratic ((N u)⁻¹ * N' * (N u)⁻¹) (y - X ω) -
          (N' * (N u)⁻¹).trace))) u := by
    unfold mixtureDensity
    apply HasDerivAt.fun_sum
    intro ω hω
    exact (hasDerivAt_gaussianDensity hN hpos.det_pos (y - X ω)).const_mul (p ω)
  convert hd using 1
  simp only [covariance_contraction hpos, pdfHessian,
    Finset.mul_sum, Finset.sum_div]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end Networks.HeatFlow
