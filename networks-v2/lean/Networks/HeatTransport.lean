import Networks.HeatTransportFisher
import Networks.HeatTransportWhiten

/-! Gaussian logarithmic Sobolev for the densities used in the heat argument. -/

noncomputable section

namespace Networks.HeatTransport

open Letters.Channel Matrix MeasureTheory Heat HeatFlow
open scoped Matrix.Norms.L2Operator

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

private theorem gaussianLogSobolev_std {p : Ω → ℝ} (X : Ω → Space n) {H : Cov n}
    (hH : H.PosDef) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    densityKL (mixtureDensity p X H) (gaussianDensity 1) ≤ relativeScoreEnergy p X H 1 / 2 := by
  let e := (Fintype.equivFin Ω).symm
  let p' := p ∘ e
  let X' := X ∘ e
  have hp' : ∀ a, 0 ≤ p' a := fun a => hp (e a)
  have hp1' : ∑ a, p' a = 1 := (e.sum_comp p).trans hp1
  have hd : mixtureDensity p' X' H = mixtureDensity p X H := by
    funext y
    exact e.sum_comp (fun a => p a * gaussianDensity H (y - X a))
  have hg (y : Space n) (i : Fin n) : pdfGrad p' X' H y i = pdfGrad p X H y i := by
    unfold pdfGrad
    exact congrArg Neg.neg (e.sum_comp fun a =>
      p a * gaussianDensity H (y - X a) * componentScore H (y - X a) i)
  have hs (y : Space n) (i : Fin n) : score p' X' H y i = score p X H y i := by
    rw [score, score, hd, hg]
  have h := gaussianLogSobolev_std_cov X' hH hp' hp1'
  simp_rw [relativeScoreEnergy, relativeScore_norm_sq]
  simpa only [hd, hs, div_eq_inv_mul, mul_one] using h

/-- The Gaussian logarithmic Sobolev inequality for a finite Gaussian mixture
with positive definite noise and an arbitrary positive definite reference. -/
theorem gaussianLogSobolev {p : Ω → ℝ} (X : Ω → Space n) {H K : Cov n}
    (hH : H.PosDef) (hK : K.PosDef) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    densityKL (mixtureDensity p X H) (gaussianDensity K) ≤ ‖K‖ / 2 *
      ∫ y, mixtureDensity p X H y * (∑ i, (score p X H y i - componentScore K y i)^2) := by
  have h := gaussianLogSobolev_of_std X hH hK hp hp1
    (fun Z _ hN => gaussianLogSobolev_std Z hN hp hp1)
  simpa only [relativeScoreEnergy, relativeScore_norm_sq] using h

end Networks.HeatTransport
