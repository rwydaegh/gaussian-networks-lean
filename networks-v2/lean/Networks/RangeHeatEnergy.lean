import Networks.RangeHeatScoreStein
import Networks.RangeHeatPush

/-! Relative score integrability and energy in standard Gaussian coordinates. -/

noncomputable section

namespace Networks.HeatFlow

open MeasureTheory ProbabilityTheory Letters.Channel Matrix Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The mixture score minus the linear Gaussian reference score with precision `P`. -/
def relativeScore (p : Ω → ℝ) (X : Ω → Space n) (H P : CovMatrix n) (y : Space n) :
    Space n :=
  WithLp.toLp 2 (score p X H y - P *ᵥ coordinates y)

theorem relativeScore_norm_sq (p : Ω → ℝ) (X : Ω → Space n) (H P : CovMatrix n)
    (y : Space n) :
    ‖relativeScore p X H P y‖ ^ 2 = ∑ i, (score p X H y i - (P *ᵥ coordinates y) i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

variable {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
  (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)

include hH hp hp1

theorem continuous_relativeScore (P : CovMatrix n) : Continuous (relativeScore p X H P) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
  apply continuous_pi
  intro i
  change Continuous (fun y => score p X H y i - (P *ᵥ coordinates y) i)
  exact (continuous_score X hH hp hp1 i).sub
    ((PiLp.continuous_apply 2 _ i).comp (toEuclideanCLM (𝕜 := ℝ) P).continuous)

private theorem polynomialGrowth_relativeScore_sq (P : CovMatrix n) :
    PolynomialGrowth (fun y => ‖relativeScore p X H P y‖ ^ 2) := by
  obtain ⟨C, hC, hscore⟩ := exists_abs_score_le X hH hp hp1
  let B := toEuclideanCLM (𝕜 := ℝ) P
  let D := C + ‖B‖
  have hlin (y : Space n) (i : Fin n) : |(P *ᵥ coordinates y) i| ≤ ‖B‖ * ‖y‖ := by
    change |B y i| ≤ _
    exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (B y) i :
      |B y i| ≤ ‖B y‖).trans (B.le_opNorm y)
  have hcoord (y : Space n) (i : Fin n) :
      |score p X H y i - (P *ᵥ coordinates y) i| ≤ D * (1 + ‖y‖) := by
    refine ((abs_sub _ _).trans (add_le_add (hscore y i) (hlin y i))).trans ?_
    dsimp [D]
    nlinarith only [norm_nonneg B]
  refine ⟨1 + (n : ℝ) * (2 * D^2), by positivity, 1, fun y => ?_⟩
  have hsum : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖y‖ - 1)]
  rw [abs_of_nonneg (sq_nonneg _), pow_one]
  change ‖relativeScore p X H P y‖ ^ 2 ≤ _
  rw [relativeScore_norm_sq]
  calc
    _ ≤ ∑ _i : Fin n, 2 * D^2 * (1 + ‖y‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hs := pow_le_pow_left₀ (abs_nonneg _) (hcoord y i) 2
      rw [sq_abs, mul_pow] at hs
      exact hs.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg D)).trans_eq (by ring))
    _ = (n : ℝ) * (2 * D^2 * (1 + ‖y‖ ^ 2)) := by simp
    _ ≤ (1 + (n : ℝ) * (2 * D^2)) * (1 + ‖y‖ ^ 2) := by
      nlinarith only [sq_nonneg ‖y‖]

private theorem integrable_relativeScore_sq (P : CovMatrix n) (a : Space n) :
    Integrable (fun y => gaussianDensity H (y - a) * ‖relativeScore p X H P y‖ ^ 2) :=
  integrable_gaussian_shift_mul hH a ((continuous_relativeScore X hH hp hp1 P).norm.pow 2)
    (polynomialGrowth_relativeScore_sq X hH hp hp1 P)

/-- The relative score is square-integrable against every Gaussian component,
including at centers with zero weight in the mixture. -/
theorem relativeScore_memLp (P : CovMatrix n) (a : Space n) :
    MemLp (fun z => relativeScore p X H P (a + covarianceSqrtEquiv hH z)) 2
      (stdGaussian (Space n)) := by
  have hc := continuous_relativeScore X hH hp hp1 P
  have hshift : Continuous (fun z => a + covarianceSqrtEquiv hH z) :=
    continuous_const.add (covarianceSqrtEquiv hH).continuous
  exact (memLp_two_iff_integrable_sq_norm (hc.comp hshift).aestronglyMeasurable).mpr
    ((gaussian_shift_integrable_iff hH a (hc.norm.pow 2).measurable).mp
      (integrable_relativeScore_sq X hH hp hp1 P a))

/-- Expand the mixture energy as the weighted sum of its component energies. -/
theorem relativeScore_mixture_energy (P : CovMatrix n) :
    (∑ ω, p ω * ∫ z, ‖relativeScore p X H P (X ω + covarianceSqrtEquiv hH z)‖ ^ 2
      ∂stdGaussian (Space n)) =
      ∫ y, mixtureDensity p X H y * ‖relativeScore p X H P y‖ ^ 2 := by
  have hm : Measurable (fun y => ‖relativeScore p X H P y‖ ^ 2) :=
    ((continuous_relativeScore X hH hp hp1 P).norm.pow 2).measurable
  have hi (ω : Ω) (_ : ω ∈ Finset.univ) : Integrable (fun y =>
      p ω * (gaussianDensity H (y - X ω) * ‖relativeScore p X H P y‖ ^ 2)) :=
    (integrable_relativeScore_sq X hH hp hp1 P (X ω)).const_mul (p ω)
  calc
    _ = ∑ ω, ∫ y, p ω * (gaussianDensity H (y - X ω) * ‖relativeScore p X H P y‖ ^ 2) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [integral_const_mul, gaussian_shift_integral hH (X ω) hm]
    _ = ∫ y, ∑ ω, p ω * (gaussianDensity H (y - X ω) * ‖relativeScore p X H P y‖ ^ 2) :=
      (integral_finsetSum _ hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [mixtureDensity, Finset.sum_mul, mul_assoc]

/-- For the matching Gaussian reference, the averaged relative score energy
is the relative Fisher information. -/
theorem relativeScore_energy {K : CovMatrix n} (hK : K.PosDef)
    (hcov : ∀ i j, (∫ y, mixtureDensity p X H y * y i * y j) = K i j) :
    (∑ ω, p ω * ∫ z, ‖relativeScore p X H K⁻¹ (X ω + covarianceSqrtEquiv hH z)‖ ^ 2
      ∂stdGaussian (Space n)) = relativeFisher p X H K := by
  rw [relativeScore_mixture_energy X hH hp hp1]
  simpa only [relativeScore_norm_sq] using matched_score_energy p X H
    (crossIntegrable_score X hH hp hp1) (crossIntegrable_score_coordinates X hH hp hp1)
    (crossIntegrable_coordinates X hH hp hp1)
    (fun i j => by simpa only [Matrix.one_apply, eq_comm] using
      mixture_integral_score_mul_coordinate X hH hp hp1 i j) hK hcov

end Networks.HeatFlow

#print axioms Networks.HeatFlow.relativeScore_memLp
#print axioms Networks.HeatFlow.relativeScore_energy
