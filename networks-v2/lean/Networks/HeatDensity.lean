import Letters.Channel
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Gaussian densities and entropy in the physical coordinates of the channel. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace Networks.Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The quadratic form in the channel's Euclidean coordinates. -/
def quadratic (H : Matrix (Fin n) (Fin n) ℝ) (x : Space n) : ℝ :=
  (fun i => x i) ⬝ᵥ (H *ᵥ fun i => x i)

/-- The reciprocal Gaussian Jacobian including the standard normal constant. -/
def gaussianNormalizer (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Real.sqrt ((2 * Real.pi) ^ n * H.det))⁻¹

/-- The density of the centered Gaussian with positive definite covariance H. -/
def gaussianDensity (H : Matrix (Fin n) (Fin n) ℝ) (x : Space n) : ℝ :=
  gaussianNormalizer H * Real.exp (-(quadratic H⁻¹ x) / 2)

/-- The density after adding independent Gaussian noise to a finite input law. -/
def mixtureDensity (p : Ω → ℝ) (X : Ω → Space n)
    (H : Matrix (Fin n) (Fin n) ℝ) (y : Space n) : ℝ :=
  ∑ ω, p ω * gaussianDensity H (y - X ω)

/-- The signed-density definition of relative entropy for positive probability densities. -/
def densityKL (f g : Space n → ℝ) : ℝ :=
  ∫ y, f y * Real.log (f y / g y)

/-- Twice the differential entropy, with the standard Gaussian value subtracted. -/
def h0 (f : Space n → ℝ) : ℝ :=
  2 * (∫ y, f y * -Real.log (f y)) -
    (n : ℝ) * Real.log (2 * Real.pi * Real.exp 1)

theorem gaussianNormalizer_pos {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    0 < gaussianNormalizer H := by
  unfold gaussianNormalizer
  exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (pow_pos (by positivity) _) hH.det_pos))

theorem gaussianDensity_pos {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (x : Space n) :
    0 < gaussianDensity H x :=
  mul_pos (gaussianNormalizer_pos hH) (Real.exp_pos _)

theorem mixtureDensity_pos {p : Ω → ℝ} (X : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (y : Space n) :
    0 < mixtureDensity p X H y := by
  have hw : ∃ ω, 0 < p ω := by
    by_contra! h
    have hz : ∀ ω, p ω = 0 := fun ω => le_antisymm (h ω) (hp ω)
    simp [hz] at hp1
  obtain ⟨ω, hω⟩ := hw
  unfold mixtureDensity
  exact Finset.sum_pos' (fun a _ => mul_nonneg (hp a) (gaussianDensity_pos hH _).le)
    ⟨ω, Finset.mem_univ _, mul_pos hω (gaussianDensity_pos hH _)⟩

/-- At fixed covariance the exponent is a smooth polynomial. -/
theorem contDiff_quadratic (H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ∞) :
    ContDiff ℝ k (quadratic H) := by
  unfold quadratic mulVec
  simp only [dotProduct]
  fun_prop

theorem contDiff_gaussianDensity (H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ∞) :
    ContDiff ℝ k (gaussianDensity H) := by
  unfold gaussianDensity
  have := contDiff_quadratic H⁻¹ k
  fun_prop

theorem contDiff_mixtureDensity (p : Ω → ℝ) (X : Ω → Space n)
    (H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ∞) :
    ContDiff ℝ k (mixtureDensity p X H) := by
  unfold mixtureDensity
  have := contDiff_gaussianDensity H k
  fun_prop

theorem log_gaussianDensity {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (y : Space n) :
    Real.log (gaussianDensity H y) =
      -((n : ℝ) * Real.log (2 * Real.pi) + Real.log H.det + quadratic H⁻¹ y) / 2 := by
  unfold gaussianDensity
  rw [Real.log_mul (gaussianNormalizer_pos hH).ne' (Real.exp_pos _).ne',
    Real.log_exp, gaussianNormalizer, Real.log_inv,
    Real.log_sqrt (mul_nonneg (by positivity) hH.det_pos.le),
    Real.log_mul (by positivity) hH.det_pos.ne', Real.log_pow]
  ring

end Networks.Heat
