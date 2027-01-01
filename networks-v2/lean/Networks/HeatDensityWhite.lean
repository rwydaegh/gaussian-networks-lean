import Networks.HeatDensity
import Networks.HeatCovarianceMeasure
import Networks.LupinNormalization

/-! White Gaussian noise in the original receiver coordinates. -/

noncomputable section

open Letters.Channel Matrix Networks.LupinDiscrete Networks.CoreScore.LupinNormalization
open scoped BigOperators

namespace Networks.Heat

variable {n : ℕ}

/-- The Gaussian with covariance `s² I` is the scaled standard density. -/
theorem gaussianDensity_white {s : ℝ} (hs : 0 < s) (x : Space n) :
    gaussianDensity (s ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      Letters.GaussianList.pdf 1 (s⁻¹ • x) / s ^ n := by
  have hInv : (s ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (s ^ 2)⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by positivity),
      one_smul, one_mul]
  have hQ : quadratic (s ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ x =
      ‖s⁻¹ • x‖ ^ 2 := by
    rw [hInv, quadratic, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s⁻¹), mul_pow,
      inv_pow, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  have hZ : gaussianNormalizer (s ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (Letters.GaussianList.mass (Space n) 1 * s ^ n)⁻¹ := by
    rw [gaussianNormalizer, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      Real.sqrt_mul (by positivity), pow_right_comm s 2 n, Real.sqrt_sq (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity), Letters.GaussianList.mass,
      mul_one, mul_one_div]
    simp only [Space, finrank_euclideanSpace_fin]
  rw [gaussianDensity, hQ, hZ, Letters.GaussianList.pdf, mul_one, mul_comm, ← div_eq_mul_inv,
    div_mul_eq_div_div]

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- At white covariance, the finite mixture agrees pointwise with the
density obtained by scaling the standard noisy observation. -/
theorem mixtureDensity_white_eq_noiseDensity (X : Ω → Space n) {p : Ω → ℝ} {s : ℝ}
    (hs : 0 < s) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (y : Space n) :
    mixtureDensity p X (s ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) y =
      noiseDensity (law p) X s y := by
  rw [mixtureDensity, noiseDensity, Letters.Smoothed.density,
    integral_finiteLaw p ⟨hp, hp1⟩, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [gaussianDensity_white hs, smul_sub, mul_div_assoc]

/-- The white-noise entropy comparison in doubled units. -/
theorem h0_mixtureDensity_white (X : Ω → Space n) {p : Ω → ℝ} {s : ℝ}
    (hs : 0 < s) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    h0 (mixtureDensity p X (s ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      2 * noiseEntropy (law p) X s - (n : ℝ) * Real.log (2 * Real.pi * Real.exp 1) := by
  rw [funext (mixtureDensity_white_eq_noiseDensity X hs hp hp1)]
  rfl

end Networks.Heat
