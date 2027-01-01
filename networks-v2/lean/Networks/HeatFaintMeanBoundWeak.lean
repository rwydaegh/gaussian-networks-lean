import Networks.HeatFaintMeanBound
import Networks.HeatFaintEnergy
import Networks.HeatFaintScoreMoments
import Networks.HeatTransportKnothe

/-! The conditional mean estimate in the coordinates of the weak observation. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory ProbabilityTheory InformationTheory
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

private theorem mixturePosteriorMean_smul_add (p : Ω → ℝ) (X A B : Ω → Space n)
    (H : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (x : Space n) :
    mixturePosteriorMean p X H (fun ω => r • B ω + A ω) x =
      r • mixturePosteriorMean p X H B x + mixturePosteriorMean p X H A x := by
  simp only [mixturePosteriorMean, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  ring

/-- The mean error of the auxiliary observation is square integrable under
the actual weak-observation density. -/
theorem faintAuxiliaryError_integrable {p : Ω → ℝ} (A B : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Integrable (fun x => faintObservationDensity p B s x * ‖faintAuxiliaryError p A B S s x‖ ^ 2) := by
  let r := 1 - 3 * s
  let L : Space n →L[ℝ] Space n := (r * Real.sqrt s) •
    S.toEuclideanLin.toContinuousLinearMap.comp (1 + s • S)⁻¹.toEuclideanLin.toContinuousLinearMap
  have hL (x : Space n) : L x + (0 : Space n) = r • gaussianBPosterior S s x := by
    rw [add_zero, gaussianBPosterior, smul_smul]
    rfl
  have he (x : Space n) : faintAuxiliaryError p A B S s x =
      mixturePosteriorMean p (fun ω => Real.sqrt s • B ω) 1 (fun ω => r • B ω + A ω) x -
        (L x + 0) := by
    rw [hL, mixturePosteriorMean_smul_add]
    simp only [faintAuxiliaryError, faintPosteriorError, faintPosteriorMean_eq_mixturePosteriorMean, r, smul_sub]
    abel
  simpa only [faintObservationDensity, he] using mixtureDensity_integrable_sq_norm_posterior_sub_affine
    (fun ω => Real.sqrt s • B ω) (fun ω => r • B ω + A ω) Matrix.PosDef.one hp hp1 L 0

/-- The finite posterior mean of any input word has an integrable squared norm
under the actual weak-observation density. -/
theorem faintPosteriorMean_integrable {p : Ω → ℝ} (B A : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (s : ℝ) :
    Integrable (fun x => faintObservationDensity p B s x * ‖faintPosteriorMean p B A s x‖ ^ 2) := by
  simpa only [faintObservationDensity, faintPosteriorMean_eq_mixturePosteriorMean,
    zero_apply, add_zero, sub_zero] using
    mixtureDensity_integrable_sq_norm_posterior_sub_affine (fun ω => Real.sqrt s • B ω) A
      Matrix.PosDef.one hp hp1 0 0

/-- The posterior error on the weak signal has an integrable squared norm. -/
theorem faintPosteriorError_integrable {p : Ω → ℝ} (B : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Integrable (fun x => faintObservationDensity p B s x * ‖faintPosteriorError p B S s x‖ ^ 2) := by
  simpa only [faintObservationDensity, faintPosteriorError, faintPosteriorMean_eq_mixturePosteriorMean] using
    mixtureDensity_integrable_sq_norm_weak_error B hp hp1 S s

/-- Joint relative entropy controls the mean gap after conditioning on the
actual weak observation. The left side is weighted by its physical density. -/
theorem faint_aux_mean_sq_le_joint_kl {p : Ω → ℝ} (A B : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s) (hs3 : 3 * s ≤ 1)
    (ν : Measure (Space n)) [IsFiniteMeasure ν]
    (η : Kernel (Space n) (Space n)) [IsMarkovKernel η]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ v : Space n, v ⬝ᵥ H *ᵥ v ≤ M * ‖v‖ ^ 2)
    (hη : ∀ x, η x = multivariateGaussian
      ((1 - 3 * s) • gaussianBPosterior S s x + (3 * Real.sqrt s) • x) H)
    (hKL : klDiv
      ((densityMeasure (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1)) ⊗ₘ faintAuxKernel p A B s)
      (ν ⊗ₘ η) ≠ ∞) :
    densityEnergy (faintObservationDensity p B s) (faintAuxiliaryError p A B S s) ≤
      (2 * M) * (klDiv
        ((densityMeasure (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1)) ⊗ₘ faintAuxKernel p A B s)
        (ν ⊗ₘ η)).toReal := by
  let X : Ω → Space n := fun ω => Real.sqrt s • B ω
  let μ := densityMeasure (mixtureDensity p X 1)
  let κ := faintAuxKernel p A B s
  let m := fun x : Space n => (1 - 3 * s) • gaussianBPosterior S s x + (3 * Real.sqrt s) • x
  let : IsProbabilityMeasure μ := mixtureDensity_isProbabilityMeasure X Matrix.PosDef.one hp hp1
  let : IsMarkovKernel κ := isMarkovKernel_faintAuxKernel hp hp1 A B hs3
  have hmean (x : Space n) : (∫ y, y ∂κ x) - m x = faintAuxiliaryError p A B S s x := by
    rw [show κ x = _ from faintAuxKernel_apply p A B s x, densityMeasure,
      faintObservationConditionalDensity_mean hp hp1 A B hs hs3 x]
    simp only [m, faintAuxiliaryError, faintPosteriorError, smul_sub]
    abel
  have hκ (x : Space n) : Integrable (fun y => y) (κ x) := by
    have hK := Matrix.PosDef.one (n := Fin n) (R := ℝ) |>.smul
      (show 0 < 1 + 3 * (1 - 3 * s) by linarith)
    rw [show κ x = _ from faintAuxKernel_apply p A B s x, densityMeasure,
      faintObservationConditionalDensity, mixtureDensity_measure _ hK
        (faintPosteriorWeight_nonneg hp B s x)]
    exact integrable_finsetSum_measure.mpr fun ω _ => IsGaussian.integrable_id.smul_measure ENNReal.ofReal_ne_top
  let d : Space n → ℝ≥0∞ := fun x => ENNReal.ofReal (mixtureDensity p X 1 x)
  have hd : Measurable d := (contDiff_mixtureDensity p X 1 0).continuous.measurable.ennreal_ofReal
  have hdf : ∀ᵐ x ∂(volume : Measure (Space n)), d x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hdval (x : Space n) : (d x).toReal = mixtureDensity p X 1 x :=
    ENNReal.toReal_ofReal (mixtureDensity_pos X Matrix.PosDef.one hp hp1 x).le
  have hi : Integrable (fun x => ‖(∫ y, y ∂κ x) - m x‖ ^ 2) μ := by
    simp only [hmean, μ, densityMeasure]
    rw [integrable_withDensity_iff_integrable_smul' hd hdf]
    simpa only [hdval, smul_eq_mul, X, faintObservationDensity] using faintAuxiliaryError_integrable A B hp hp1 S s
  have hh := integral_conditional_mean_sq_le_joint_kl μ ν κ η m hH hM hbound
    (ae_of_all _ hκ) (ae_of_all _ hη) hi hKL
  simp only [hmean] at hh
  change (∫ x, ‖faintAuxiliaryError p A B S s x‖ ^ 2 ∂volume.withDensity d) ≤ _ at hh
  simpa only [integral_withDensity_eq_integral_toReal_smul hd hdf, hdval, smul_eq_mul,
    densityEnergy, faintObservationDensity, X, μ, κ] using hh

end Networks.Heat
