import Networks.HeatDensity
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Derivative kernels and Fisher information of a finite Gaussian mixture. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory
open scoped BigOperators

namespace Networks.HeatFlow

open Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

abbrev CovMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The linear score of one Gaussian component, evaluated at its displacement. -/
def componentScore (H : CovMatrix n) (y : Space n) (i : Fin n) : ℝ :=
  (H⁻¹ *ᵥ fun j => y j) i

/-- The coordinate derivatives of the mixture density. -/
def pdfGrad (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n) (y : Space n) (i : Fin n) : ℝ :=
  -(∑ ω, p ω * gaussianDensity H (y - X ω) * componentScore H (y - X ω) i)

/-- The coordinate Hessian of the mixture density. -/
def pdfHessian (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n)
    (y : Space n) (i j : Fin n) : ℝ :=
  ∑ ω, p ω * gaussianDensity H (y - X ω) *
    (componentScore H (y - X ω) i * componentScore H (y - X ω) j - H⁻¹ i j)

/-- Negative log-density gradient. -/
def score (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n) (y : Space n) (i : Fin n) : ℝ :=
  -pdfGrad p X H y i / mixtureDensity p X H y

/-- Fisher information matrix in channel coordinates. -/
def fisher (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n) : CovMatrix n :=
  fun i j => ∫ y, mixtureDensity p X H y * score p X H y i * score p X H y j

/-- Trace excess over a Gaussian of matching covariance. -/
def relativeFisher (p : Ω → ℝ) (X : Ω → Space n) (H K : CovMatrix n) : ℝ :=
  Matrix.trace (fisher p X H - K⁻¹)

theorem mixtureDensity_mul_score {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (y : Space n) (i : Fin n) :
    mixtureDensity p X H y * score p X H y i = -pdfGrad p X H y i := by
  unfold score
  have hn := (mixtureDensity_pos X hH hp hp1 y).ne'
  field_simp

end Networks.HeatFlow
