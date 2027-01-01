import Networks.HeatFlowBounds
import Networks.HeatFlowIBP
import Networks.HeatFlowCramer
import Networks.HeatDensityEnvelope
import Networks.HeatDensityNormalize

/-! Concrete integrability for fixed finite Gaussian mixtures. -/

noncomputable section

namespace Networks.HeatFlow

open Letters.Channel Matrix MeasureTheory Heat
open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- A polynomial bound in the squared Euclidean norm. -/
def PolynomialGrowth (f : Space n → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ 2) ^ k

theorem PolynomialGrowth.mul {f g : Space n → ℝ}
    (hf : PolynomialGrowth f) (hg : PolynomialGrowth g) :
    PolynomialGrowth (fun y => f y * g y) := by
  obtain ⟨C, hC, k, hf⟩ := hf
  obtain ⟨D, hD, l, hg⟩ := hg
  refine ⟨C * D, mul_pos hC hD, k + l, fun y => ?_⟩
  rw [abs_mul, pow_add]
  calc
    _ ≤ (C * (1 + ‖y‖ ^ 2) ^ k) * (D * (1 + ‖y‖ ^ 2) ^ l) :=
      mul_le_mul (hf y) (hg y) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem PolynomialGrowth.neg {f : Space n → ℝ} (hf : PolynomialGrowth f) :
    PolynomialGrowth (fun y => -f y) := by
  simpa only [PolynomialGrowth, abs_neg] using hf

theorem polynomialGrowth_coordinate (i : Fin n) :
    PolynomialGrowth (fun y : Space n => y i) := by
  refine ⟨1, zero_lt_one, 1, fun y => ?_⟩
  have hi : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  simp only [pow_one, one_mul]
  nlinarith [sq_nonneg (‖y‖ - 1)]

theorem continuous_componentScore (H : CovMatrix n) (i : Fin n) :
    Continuous (fun y => componentScore H y i) := by
  unfold componentScore Matrix.mulVec dotProduct
  fun_prop

theorem continuous_pdfGrad (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n) (i : Fin n) :
    Continuous (fun y => pdfGrad p X H y i) := by
  unfold pdfGrad componentScore gaussianDensity quadratic Matrix.mulVec dotProduct
  fun_prop

theorem continuous_pdfHessian (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n)
    (i j : Fin n) : Continuous (fun y => pdfHessian p X H y i j) := by
  unfold pdfHessian componentScore gaussianDensity quadratic Matrix.mulVec dotProduct
  fun_prop

theorem continuous_score {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (i : Fin n) :
    Continuous (fun y => score p X H y i) :=
  (continuous_pdfGrad p X H i).neg.div (contDiff_mixtureDensity p X H 0).continuous
    (fun y => (mixtureDensity_pos X hH hp hp1 y).ne')

theorem polynomialGrowth_score {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (i : Fin n) :
    PolynomialGrowth (fun y => score p X H y i) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_score_le X hH hp hp1
  refine ⟨2 * C, by positivity, 1, fun y => ?_⟩
  have hr : 1 + ‖y‖ ≤ 2 * (1 + ‖y‖ ^ 2) := by
    nlinarith [sq_nonneg (‖y‖ - 1)]
  exact (hb y i).trans (by simpa only [pow_one, mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left hr hC.le)

theorem polynomialGrowth_log_density {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    PolynomialGrowth (fun y => Real.log (mixtureDensity p X H y)) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_log_mixtureDensity_le X hH hp hp1
  exact ⟨C, hC, 1, by simpa only [pow_one] using hb⟩

theorem integrable_of_mixture_polynomial_bound {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {f : Space n → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : 0 < C) (k : ℕ)
    (hb : ∀ y, |f y| ≤ mixtureDensity p X H y * (C * (1 + ‖y‖ ^ 2) ^ k)) :
    Integrable f := by
  obtain ⟨c, hc, D, hD, hd⟩ := exists_mixtureDensity_decay X hH hp hp1
  apply integrable_of_radial_bound hf hc (D * C) k
  intro y
  calc
    _ ≤ mixtureDensity p X H y * (C * (1 + ‖y‖ ^ 2) ^ k) := hb y
    _ ≤ (D * Real.exp (-c * ‖y‖ ^ 2)) * (C * (1 + ‖y‖ ^ 2) ^ k) :=
      mul_le_mul_of_nonneg_right (hd y) (by positivity)
    _ = _ := by ring

theorem integrable_density_mul_of_polynomialGrowth {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {f : Space n → ℝ} (hf : AEStronglyMeasurable f volume) (hb : PolynomialGrowth f) :
    Integrable (fun y => mixtureDensity p X H y * f y) := by
  obtain ⟨C, hC, k, hb⟩ := hb
  apply integrable_of_mixture_polynomial_bound X hH hp hp1
    (((contDiff_mixtureDensity p X H 0).continuous.aestronglyMeasurable).mul hf) hC k
  intro y
  simp only [Pi.mul_apply]
  rw [abs_mul, abs_of_pos (mixtureDensity_pos X hH hp hp1 y)]
  exact mul_le_mul_of_nonneg_left (hb y) (mixtureDensity_pos X hH hp hp1 y).le

theorem integrable_density_mul_coordinate {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i : Fin n) : Integrable (fun y => mixtureDensity p X H y * y i) :=
  integrable_density_mul_of_polynomialGrowth X hH hp hp1
    (by fun_prop) (polynomialGrowth_coordinate i)

theorem integrable_density_mul_score {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i : Fin n) : Integrable (fun y => mixtureDensity p X H y * score p X H y i) :=
  integrable_density_mul_of_polynomialGrowth X hH hp hp1
    (continuous_score X hH hp hp1 i).aestronglyMeasurable
    (polynomialGrowth_score X hH hp hp1 i)

theorem integrable_density_mul_log {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    Integrable (fun y => mixtureDensity p X H y * Real.log (mixtureDensity p X H y)) :=
  integrable_density_mul_of_polynomialGrowth X hH hp hp1
    (Real.measurable_log.comp (contDiff_mixtureDensity p X H 0).continuous.measurable).aestronglyMeasurable
    (polynomialGrowth_log_density X hH hp hp1)

theorem integrable_density_mul_neg_log {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    Integrable (fun y => mixtureDensity p X H y * -Real.log (mixtureDensity p X H y)) := by
  convert (integrable_density_mul_log X hH hp hp1).neg using 1
  ext y
  simp only [Pi.neg_apply, mul_neg]

theorem crossIntegrable_coordinates {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    CrossIntegrable volume (mixtureDensity p X H) coordinates coordinates := by
  intro i j
  simpa only [coordinates, mul_assoc] using
    integrable_density_mul_of_polynomialGrowth X hH hp hp1 (by fun_prop)
      ((polynomialGrowth_coordinate i).mul (polynomialGrowth_coordinate j))

theorem crossIntegrable_score {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    CrossIntegrable volume (mixtureDensity p X H) (score p X H) (score p X H) := by
  intro i j
  simpa only [mul_assoc, Pi.mul_apply] using
    integrable_density_mul_of_polynomialGrowth X hH hp hp1
      ((continuous_score X hH hp hp1 i).aestronglyMeasurable.mul
        (continuous_score X hH hp hp1 j).aestronglyMeasurable)
      ((polynomialGrowth_score X hH hp hp1 i).mul (polynomialGrowth_score X hH hp hp1 j))

theorem crossIntegrable_score_coordinates {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    CrossIntegrable volume (mixtureDensity p X H) (score p X H) coordinates := by
  intro i j
  simpa only [coordinates, mul_assoc, Pi.mul_apply] using
    integrable_density_mul_of_polynomialGrowth X hH hp hp1
      ((continuous_score X hH hp hp1 i).aestronglyMeasurable.mul (by fun_prop))
      ((polynomialGrowth_score X hH hp hp1 i).mul (polynomialGrowth_coordinate j))

theorem integrable_pdfGrad {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i : Fin n) : Integrable (fun y => pdfGrad p X H y i) := by
  have hi := (integrable_density_mul_score X hH hp hp1 i).neg
  convert hi using 1
  ext y
  simp only [Pi.neg_apply, mixtureDensity_mul_score X hH hp hp1, neg_neg]

theorem integrable_pdfGrad_mul_coordinate {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i j : Fin n) : Integrable (fun y => pdfGrad p X H y i * y j) := by
  have hi := (crossIntegrable_score_coordinates X hH hp hp1 i j).neg
  convert hi using 1
  ext y
  simp only [Pi.neg_apply, coordinates, mixtureDensity_mul_score X hH hp hp1, neg_mul, neg_neg]

theorem integrable_pdfGrad_mul_log {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i : Fin n) : Integrable (fun y => pdfGrad p X H y i * Real.log (mixtureDensity p X H y)) := by
  have hi := (integrable_density_mul_of_polynomialGrowth X hH hp hp1
    ((continuous_score X hH hp hp1 i).aestronglyMeasurable.mul
      (Real.measurable_log.comp (contDiff_mixtureDensity p X H 0).continuous.measurable).aestronglyMeasurable)
    ((polynomialGrowth_score X hH hp hp1 i).mul (polynomialGrowth_log_density X hH hp hp1))).neg
  convert hi using 1
  ext y
  simp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply, ← mul_assoc,
    mixtureDensity_mul_score X hH hp hp1, neg_mul, neg_neg]

theorem integrable_pdfGrad_mul_pdfGrad_div {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i j : Fin n) : Integrable (fun y => pdfGrad p X H y i * pdfGrad p X H y j /
      mixtureDensity p X H y) := by
  simpa only [fisher_integrand_eq p X hH hp hp1] using
    crossIntegrable_score X hH hp hp1 i j

theorem integrable_pdfHessian {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i j : Fin n) : Integrable (fun y => pdfHessian p X H y i j) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_pdfHessian_le X hH hp
  apply integrable_of_mixture_polynomial_bound X hH hp hp1
    (continuous_pdfHessian p X H i j).aestronglyMeasurable hC 1
  simpa only [pow_one] using fun y => hb y i j

theorem integrable_pdfHessian_mul_log {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i j : Fin n) : Integrable (fun y => pdfHessian p X H y i j *
      Real.log (mixtureDensity p X H y)) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_pdfHessian_le X hH hp
  obtain ⟨D, hD, hl⟩ := exists_abs_log_mixtureDensity_le X hH hp hp1
  apply integrable_of_mixture_polynomial_bound X hH hp hp1
    ((continuous_pdfHessian p X H i j).aestronglyMeasurable.mul
      (Real.measurable_log.comp (contDiff_mixtureDensity p X H 0).continuous.measurable).aestronglyMeasurable)
    (mul_pos hC hD) 2
  intro y
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [abs_mul]
  calc
    _ ≤ (mixtureDensity p X H y * (C * (1 + ‖y‖ ^ 2))) *
        (D * (1 + ‖y‖ ^ 2)) :=
      mul_le_mul (hb y i j) (hl y) (abs_nonneg _)
        (mul_nonneg (mixtureDensity_pos X hH hp hp1 y).le (by positivity))
    _ = _ := by ring

theorem mixture_integral_pdfHessian_eq_zero {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i j : Fin n) : (∫ y, pdfHessian p X H y i j) = 0 :=
  integral_pdfHessian_eq_zero p X hH i j (integrable_pdfGrad X hH hp hp1 j)
    (integrable_pdfHessian X hH hp hp1 i j)

theorem mixture_integral_pdfHessian_mul_log {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i j : Fin n) : (∫ y, pdfHessian p X H y i j * Real.log (mixtureDensity p X H y)) =
      -fisher p X H i j :=
  integral_pdfHessian_mul_log p X hH hp hp1 i j (integrable_pdfGrad_mul_log X hH hp hp1 j)
    (integrable_pdfHessian_mul_log X hH hp hp1 i j)
    (integrable_pdfGrad_mul_pdfGrad_div X hH hp hp1 i j)

theorem mixture_integral_score_mul_coordinate {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i j : Fin n) : (∫ y, mixtureDensity p X H y * score p X H y i * y j) =
      (if j = i then 1 else 0 : ℝ) :=
  integral_score_mul_coordinate p X hH hp hp1 i j (mixtureDensity_integrable p X hH)
    (mixtureDensity_integral X hH hp hp1) (integrable_density_mul_coordinate X hH hp hp1 j)
    (integrable_pdfGrad_mul_coordinate X hH hp hp1 i j)

theorem mixture_integral_score_eq_zero {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (i : Fin n) : (∫ y, mixtureDensity p X H y * score p X H y i) = 0 :=
  integral_score_eq_zero p X hH hp hp1 i (mixtureDensity_integrable p X hH)
    (integrable_pdfGrad X hH hp hp1 i)

theorem score_coordinate_crossMoment {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    crossMoment volume (mixtureDensity p X H) (score p X H) coordinates = 1 := by
  ext i j
  simpa only [crossMoment, coordinates, Matrix.one_apply, eq_comm] using
    mixture_integral_score_mul_coordinate X hH hp hp1 i j

end Networks.HeatFlow
