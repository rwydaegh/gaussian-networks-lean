import Networks.RangeHeatPairs

/-! The centered Hessian on the alphabet of the observed word. -/

noncomputable section
namespace Networks.HeatFlow
open MeasureTheory ProbabilityTheory Letters Letters.Channel Matrix Heat HeatReplace
open HeatPosterior Posterior
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Classical

variable {Ω I : Type*} [Fintype Ω] [Fintype I] {n : ℕ} {p : Ω → ℝ} {H : CovMatrix n}

variable (X : Ω → Space n) (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1)
include hH hp hp1

theorem centered_score_hermitian (a : Space n) :
    (meanScoreDerivative p X H a - fisher p X H).IsHermitian :=
  (meanScoreDerivative_symm (p := p) X hH a).sub (fisher_posSemidef X hH hp hp1).isHermitian

variable (g : Ω → I) (v : I → Space n) (hX : ∀ ω, X ω = v (g ω))
include hX

theorem marginal_centered_score_sum :
    ∑ i, marginal g p i • (meanScoreDerivative p X H (v i) - fisher p X H) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, marginal_sum p g, hp1,
    one_smul, sub_eq_zero]
  have h := average_meanScoreDerivative X hH hp hp1
  ext j k
  replace h := congrArg (fun M : CovMatrix n => M j k) h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hX] at h ⊢
  exact (marginal_sum_mul p g (fun i => meanScoreDerivative p X H (v i) j k)).trans h

theorem marginal_centered_bessel {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    (hcov : ∀ i j : Fin n, (∫ y : Space n, mixtureDensity p X H y * y i * y j) = K i j)
    (hhalf : (H - (1/2 : ℝ) • (1 : CovMatrix n)).PosSemidef) :
    (∑ i, marginal g p i * froSq (meanScoreDerivative p X H (v i) - fisher p X H)) ≤
      2 * relativeFisher p X H K := by
  rw [marginal_sum_mul p g (fun i =>
    froSq (meanScoreDerivative p X H (v i) - fisher p X H))]
  simpa only [hX] using centered_bessel X hH hp hp1 hK hcov hhalf

end Networks.HeatFlow

#print axioms Networks.HeatFlow.marginal_centered_score_sum
#print axioms Networks.HeatFlow.marginal_centered_bessel
