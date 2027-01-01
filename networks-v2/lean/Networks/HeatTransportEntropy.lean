import Networks.HeatFlowData
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The finite-mixture Ornstein–Uhlenbeck interpolation in physical coordinates. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory Set
open scoped BigOperators

namespace Networks.HeatTransport

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

abbrev Cov (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- At parameter r, retain r of the observation and add independent covariance
(1 - r²) H. The shared covariance of the resulting mixture is this matrix. -/
def ouCov (H N : Cov n) (r : ℝ) : Cov n :=
  (1 - r ^ 2) • H + r ^ 2 • N

/-- The density of the finite mixture after the Gaussian interpolation. -/
def ouDensity (p : Ω → ℝ) (X : Ω → Space n) (H N : Cov n)
    (r : ℝ) (y : Space n) : ℝ :=
  Heat.mixtureDensity p (fun ω => r • X ω) (ouCov H N r) y

/-- The entropy relative to the stationary Gaussian at interpolation parameter r. -/
def ouEntropy (p : Ω → ℝ) (X : Ω → Space n) (H N : Cov n) (r : ℝ) : ℝ :=
  Heat.densityKL (ouDensity p X H N r) (Heat.gaussianDensity H)

@[simp] theorem ouCov_zero (H N : Cov n) : ouCov H N 0 = H := by simp [ouCov]

@[simp] theorem ouCov_one (H N : Cov n) : ouCov H N 1 = N := by simp [ouCov]

theorem ouCov_posDef {H N : Cov n} (hH : H.PosDef) (hN : N.PosDef)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : (ouCov H N r).PosDef := by
  rcases eq_or_lt_of_le hr.1 with h | h
  · simpa [← h] using hH
  unfold ouCov
  apply Matrix.PosDef.posSemidef_add _ (hN.smul (pow_pos h 2))
  exact hH.posSemidef.smul (sub_nonneg.mpr
    (by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]))

@[simp] theorem ouDensity_one (p : Ω → ℝ) (X : Ω → Space n) (H N : Cov n) :
    ouDensity p X H N 1 = Heat.mixtureDensity p X N := by
  funext y
  simp [ouDensity, Heat.mixtureDensity]

theorem ouDensity_zero {p : Ω → ℝ} (hp : ∑ ω, p ω = 1) (X : Ω → Space n)
    (H N : Cov n) : ouDensity p X H N 0 = Heat.gaussianDensity H := by
  funext y
  simp [ouDensity, Heat.mixtureDensity, ← Finset.sum_mul, hp]

@[simp] theorem ouEntropy_one (p : Ω → ℝ) (X : Ω → Space n) (H N : Cov n) :
    ouEntropy p X H N 1 = Heat.densityKL (Heat.mixtureDensity p X N)
      (Heat.gaussianDensity H) := by
  simp [ouEntropy]

theorem ouEntropy_zero {p : Ω → ℝ} (hp : ∑ ω, p ω = 1) (X : Ω → Space n)
    {H : Cov n} (hH : H.PosDef) (N : Cov n) : ouEntropy p X H N 0 = 0 := by
  rw [ouEntropy, ouDensity_zero hp, Heat.densityKL]
  simp [div_self (Heat.gaussianDensity_pos hH _).ne']

/-- Integrating the relative entropy derivative and the Fisher contraction in the
retained-signal parameter gives the Gaussian logarithmic Sobolev coefficient. -/
theorem entropy_le_half_fisher {D J : ℝ → ℝ}
    (hD : ContinuousOn D (Icc (0 : ℝ) 1)) (h0 : D 0 = 0)
    (hDiff : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt D (J r / r) r)
    (hJ : ∀ r ∈ Ioo (0 : ℝ) 1, J r ≤ r ^ 2 * J 1) :
    D 1 ≤ J 1 / 2 := by
  have hMon : MonotoneOn (fun r : ℝ => r ^ 2 * (J 1 / 2) - D r) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => r * J 1 - J r / r) (convex_Icc 0 1)
      ((continuousOn_id.pow 2 |>.mul continuousOn_const).sub hD) ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      have hd := (((hasDerivAt_id r).pow 2).mul_const (J 1 / 2)).sub (hDiff r hr)
      have hd' : HasDerivAt (fun t : ℝ => t ^ 2 * (J 1 / 2) - D t) _ r := hd
      convert hd'.hasDerivWithinAt using 1
      norm_num
      ring
    · intro r hr
      rw [interior_Icc] at hr
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hr.1).mpr
      convert hJ r hr using 1
      ring
  have h := hMon (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp) (by norm_num)
  simpa [h0, sub_nonneg] using h

/-- The OU version of the entropy interpolation estimate for the actual densities. -/
theorem mixture_entropy_le_half_fisher
    {p : Ω → ℝ} (hp : ∑ ω, p ω = 1) (X : Ω → Space n)
    {H : Cov n} (hH : H.PosDef) (N : Cov n) (J : ℝ → ℝ)
    (hD : ContinuousOn (ouEntropy p X H N) (Icc (0 : ℝ) 1))
    (hDiff : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (ouEntropy p X H N) (J r / r) r)
    (hJ : ∀ r ∈ Ioo (0 : ℝ) 1, J r ≤ r ^ 2 * J 1) :
    Heat.densityKL (Heat.mixtureDensity p X N) (Heat.gaussianDensity H) ≤ J 1 / 2 := by
  simpa using entropy_le_half_fisher hD (ouEntropy_zero hp X hH N) hDiff hJ

/-- The covariance matrix after applying the linear map represented by A. -/
def pushCov (A H : Cov n) : Cov n := A * H * Aᵀ

theorem pushCov_posDef {A H : Cov n} (hA : A.det ≠ 0) (hH : H.PosDef) :
    (pushCov A H).PosDef := by
  have ha := Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
  simpa [pushCov] using hH.mul_mul_conjTranspose_same ha

private theorem pushCov_inv_mulVec {A : Cov n} (hA : A.det ≠ 0) (H : Cov n)
    (v : Fin n → ℝ) :
    (pushCov A H)⁻¹ *ᵥ (A *ᵥ v) = A⁻¹ᵀ *ᵥ (H⁻¹ *ᵥ v) := by
  have hunit := isUnit_iff_ne_zero.mpr hA
  have hv : A⁻¹ *ᵥ (A *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  simp only [pushCov, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    ← Matrix.mulVec_mulVec, hv]

private theorem quadratic_pushCov_inv {A : Cov n} (hA : A.det ≠ 0) (H : Cov n)
    (x : Space n) :
    Heat.quadratic (pushCov A H)⁻¹ (A.toEuclideanLin x) =
      Heat.quadratic H⁻¹ x := by
  let v : Fin n → ℝ := x
  have hunit := isUnit_iff_ne_zero.mpr hA
  change (A *ᵥ v) ⬝ᵥ ((pushCov A H)⁻¹ *ᵥ (A *ᵥ v)) = v ⬝ᵥ (H⁻¹ *ᵥ v)
  rw [pushCov_inv_mulVec hA, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, dotProduct_comm]

/-- The Gaussian density transforms with the inverse absolute determinant. -/
theorem gaussianDensity_pushCov {A H : Cov n} (hA : A.det ≠ 0) (_hH : H.PosDef)
    (x : Space n) :
    Heat.gaussianDensity (pushCov A H) (A.toEuclideanLin x) =
      |A.det|⁻¹ * Heat.gaussianDensity H x := by
  unfold Heat.gaussianDensity Heat.gaussianNormalizer
  rw [quadratic_pushCov_inv hA, pushCov, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  have hfactor :
      (2 * Real.pi) ^ n * (A.det * H.det * A.det) =
        A.det ^ 2 * ((2 * Real.pi) ^ n * H.det) := by ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_inv]
  ring

/-- All components of the finite mixture receive the same Jacobian. -/
theorem mixtureDensity_pushCov (p : Ω → ℝ) (X : Ω → Space n)
    {A H : Cov n} (hA : A.det ≠ 0) (hH : H.PosDef) (x : Space n) :
    Heat.mixtureDensity p (fun ω => A.toEuclideanLin (X ω)) (pushCov A H)
        (A.toEuclideanLin x) =
      |A.det|⁻¹ * Heat.mixtureDensity p X H x := by
  simp only [Heat.mixtureDensity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← map_sub, gaussianDensity_pushCov hA hH]
  ring

/-- Lebesgue change of variables under an invertible matrix. -/
theorem integral_comp_toEuclideanLin {A : Cov n} (hA : A.det ≠ 0)
    (f : Space n → ℝ) :
    (∫ x, f (A.toEuclideanLin x)) = |A.det|⁻¹ * ∫ x, f x := by
  have hd : LinearMap.det A.toEuclideanLin = A.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  let e := (A.toEuclideanLin.equivOfDetNeZero (hd.symm ▸ hA)).toContinuousLinearEquiv
    |>.toHomeomorph |>.toMeasurableEquiv
  calc
    (∫ x, f (A.toEuclideanLin x)) = ∫ y, f y ∂volume.map A.toEuclideanLin :=
      (integral_map_equiv e f).symm
    _ = _ := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd.symm ▸ hA), hd,
        abs_inv, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
      rfl

/-- Relative entropy of a smoothed finite mixture is invariant under invertible
linear changes of coordinates applied to both laws. -/
theorem densityKL_pushCov (p : Ω → ℝ) (X : Ω → Space n)
    {A H N : Cov n} (hA : A.det ≠ 0) (hH : H.PosDef) (hN : N.PosDef) :
    Heat.densityKL (Heat.mixtureDensity p (fun ω => A.toEuclideanLin (X ω)) (pushCov A N))
      (Heat.gaussianDensity (pushCov A H)) =
    Heat.densityKL (Heat.mixtureDensity p X N) (Heat.gaussianDensity H) := by
  unfold Heat.densityKL
  let g (y : Space n) :=
    Heat.mixtureDensity p (fun ω => A.toEuclideanLin (X ω)) (pushCov A N) y *
      Real.log (Heat.mixtureDensity p (fun ω => A.toEuclideanLin (X ω)) (pushCov A N) y /
        Heat.gaussianDensity (pushCov A H) y)
  let f (y : Space n) :=
    Heat.mixtureDensity p X N y *
      Real.log (Heat.mixtureDensity p X N y / Heat.gaussianDensity H y)
  change (∫ y, g y) = ∫ y, f y
  have he (y : Space n) : g (A.toEuclideanLin y) = |A.det|⁻¹ * f y := by
    dsimp [g, f]
    rw [mixtureDensity_pushCov p X hA hN, gaussianDensity_pushCov hA hH,
      mul_div_mul_left _ _ (by positivity : |A.det|⁻¹ ≠ 0)]
    ring
  have hi := integral_comp_toEuclideanLin hA g
  simp_rw [he, integral_const_mul] at hi
  exact mul_left_cancel₀ (by positivity : |A.det|⁻¹ ≠ 0) hi.symm

/-- The negative Gaussian score transforms by the inverse transpose. -/
theorem componentScore_pushCov {A H : Cov n} (hA : A.det ≠ 0) (x : Space n) :
    HeatFlow.componentScore (pushCov A H) (A.toEuclideanLin x) =
      A⁻¹ᵀ *ᵥ HeatFlow.componentScore H x :=
  pushCov_inv_mulVec hA H x

private theorem pdfGrad_eq_neg_sum (p : Ω → ℝ) (X : Ω → Space n)
    (H : Cov n) (x : Space n) :
    HeatFlow.pdfGrad p X H x =
      -∑ ω, (p ω * Heat.gaussianDensity H (x - X ω)) •
        HeatFlow.componentScore H (x - X ω) := by
  funext i
  simp [HeatFlow.pdfGrad, Finset.sum_apply]

/-- The mixture gradient transforms by the inverse transpose and the density Jacobian. -/
theorem pdfGrad_pushCov (p : Ω → ℝ) (X : Ω → Space n)
    {A H : Cov n} (hA : A.det ≠ 0) (hH : H.PosDef) (x : Space n) :
    HeatFlow.pdfGrad p (fun ω => A.toEuclideanLin (X ω)) (pushCov A H)
        (A.toEuclideanLin x) =
      |A.det|⁻¹ • (A⁻¹ᵀ *ᵥ HeatFlow.pdfGrad p X H x) := by
  simp only [pdfGrad_eq_neg_sum, ← map_sub, gaussianDensity_pushCov hA hH,
    componentScore_pushCov hA]
  simp only [← mulVecLin_apply, map_neg, map_sum, map_smul, smul_neg,
    Finset.smul_sum, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  ring

/-- The mixture's negative log-density gradient transforms by the inverse transpose. -/
theorem score_pushCov {p : Ω → ℝ} (X : Ω → Space n)
    {A H : Cov n} (hA : A.det ≠ 0) (hH : H.PosDef)
    (x : Space n) :
    HeatFlow.score p (fun ω => A.toEuclideanLin (X ω)) (pushCov A H)
        (A.toEuclideanLin x) =
      A⁻¹ᵀ *ᵥ HeatFlow.score p X H x := by
  have hscore (w : Ω → Space n) (N : Cov n) (z : Space n) :
      HeatFlow.score p w N z =
        (Heat.mixtureDensity p w N z)⁻¹ • (-HeatFlow.pdfGrad p w N z) := by
    funext j
    simp [HeatFlow.score, div_eq_mul_inv, mul_comm]
  rw [hscore, hscore, mixtureDensity_pushCov p X hA hH, pdfGrad_pushCov p X hA hH]
  simp only [← mulVecLin_apply, map_smul, map_neg, ← smul_neg, smul_smul]
  congr 1
  field_simp [abs_ne_zero.mpr hA]

/-- The score Gram matrix transforms by inverse congruence. -/
theorem fisher_pushCov (p : Ω → ℝ) (X : Ω → Space n)
    {A H : Cov n} (hA : A.det ≠ 0) (hH : H.PosDef)
    (hInt : ∀ i j, Integrable (fun y => Heat.mixtureDensity p X H y *
      HeatFlow.score p X H y i * HeatFlow.score p X H y j)) :
    HeatFlow.fisher p (fun ω => A.toEuclideanLin (X ω)) (pushCov A H) =
      A⁻¹ᵀ * (HeatFlow.fisher p X H * A⁻¹) := by
  ext i j
  let f := Heat.mixtureDensity p X H
  let g := Heat.mixtureDensity p (fun ω => A.toEuclideanLin (X ω)) (pushCov A H)
  let u := HeatFlow.score p X H
  let v := HeatFlow.score p (fun ω => A.toEuclideanLin (X ω)) (pushCov A H)
  let d := |A.det|
  let k := A⁻¹
  let F (y : Space n) := f y * (kᵀ *ᵥ u y) i * (kᵀ *ᵥ u y) j
  let G (y : Space n) := g y * v y i * v y j
  have he (y : Space n) : G (A.toEuclideanLin y) = d⁻¹ * F y := by
    dsimp [G, g, v]
    rw [mixtureDensity_pushCov p X hA hH, score_pushCov X hA hH]
    change d⁻¹ * f y * (kᵀ *ᵥ u y) i * (kᵀ *ᵥ u y) j = _
    unfold F
    ring
  have hi := integral_comp_toEuclideanLin hA G
  simp_rw [he, integral_const_mul] at hi
  have hIntegral : (∫ y, G y) = ∫ y, F y :=
    mul_left_cancel₀ (inv_ne_zero (abs_ne_zero.mpr hA)) hi.symm
  change (∫ y, G y) = (kᵀ * (HeatFlow.fisher p X H * k)) i j
  rw [hIntegral]
  have hsum (y : Space n) : F y =
      ∑ a, ∑ b, (k a i * k b j) * (f y * u y a * u y b) := by
    simp only [F, mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hterm (a b : Fin n) : Integrable
      (fun y => (k a i * k b j) * (f y * u y a * u y b)) :=
    (hInt a b).const_mul _
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hterm a b))]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hterm a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  change (k a i * k b j) * HeatFlow.fisher p X H a b = _
  ring

/-- Under an invertible linear change of coordinates, twice the differential
entropy increases by twice the logarithm of the absolute determinant. -/
theorem h0_pushCov {p : Ω → ℝ} (X : Ω → Space n)
    {A H : Cov n} (hA : A.det ≠ 0) (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hMass : (∫ y, Heat.mixtureDensity p X H y) = 1)
    (hInt : Integrable (fun y => Heat.mixtureDensity p X H y *
      -Real.log (Heat.mixtureDensity p X H y))) :
    Heat.h0 (Heat.mixtureDensity p (fun ω => A.toEuclideanLin (X ω)) (pushCov A H)) =
      Heat.h0 (Heat.mixtureDensity p X H) + 2 * Real.log |A.det| := by
  let f := Heat.mixtureDensity p X H
  let g := Heat.mixtureDensity p (fun ω => A.toEuclideanLin (X ω)) (pushCov A H)
  let d := |A.det|
  have hd : d ≠ 0 := abs_ne_zero.mpr hA
  have hdi : d⁻¹ ≠ 0 := inv_ne_zero hd
  have he (y : Space n) : g (A.toEuclideanLin y) * -Real.log (g (A.toEuclideanLin y)) =
      d⁻¹ * (f y * -Real.log (f y) + Real.log d * f y) := by
    change Heat.mixtureDensity p (fun ω => A.toEuclideanLin (X ω)) (pushCov A H)
        (A.toEuclideanLin y) * -Real.log (Heat.mixtureDensity p
        (fun ω => A.toEuclideanLin (X ω)) (pushCov A H) (A.toEuclideanLin y)) = _
    rw [mixtureDensity_pushCov p X hA hH]
    change d⁻¹ * f y * -Real.log (d⁻¹ * f y) = _
    rw [Real.log_mul hdi (Heat.mixtureDensity_pos X hH hp hp1 y).ne', Real.log_inv]
    ring
  have hi := integral_comp_toEuclideanLin hA (fun y => g y * -Real.log (g y))
  have hIf : Integrable f := integrable_of_integral_eq_one hMass
  simp only [he, integral_const_mul] at hi
  have hIntegral := mul_left_cancel₀ hdi hi.symm
  have hsum : (∫ y, f y * -Real.log (f y) + Real.log d * f y) =
      (∫ y, f y * -Real.log (f y)) + Real.log d := by
    rw [integral_add hInt (hIf.const_mul _), integral_const_mul,
      show (∫ y, f y) = 1 from hMass, mul_one]
  unfold Heat.h0
  change 2 * (∫ y, g y * -Real.log (g y)) - _ =
    2 * (∫ y, f y * -Real.log (f y)) - _ + 2 * Real.log d
  rw [hIntegral, hsum]
  ring

end Networks.HeatTransport
