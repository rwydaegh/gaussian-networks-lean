import Networks.HeatFaintEnergy
import Networks.HeatTransport

/-! Gaussian logarithmic Sobolev applied to the weak observation. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {Ω : Type*} [Fintype Ω]

private theorem faint_coordinate_score_sq {p : Ω → ℝ} (B : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hH : (1 + s • S).PosDef) (x : Space n) :
    (∑ i, (HeatFlow.score p (fun ω => Real.sqrt s • B ω) 1 x i -
      HeatFlow.componentScore (1 + s • S) x i) ^ 2) =
      s * ‖faintPosteriorError p B S s x‖ ^ 2 := by
  let v : Space n := WithLp.toLp 2 (fun i =>
    HeatFlow.score p (fun ω => Real.sqrt s • B ω) 1 x i -
      HeatFlow.componentScore (1 + s • S) x i)
  let u := Real.sqrt s • faintPosteriorError p B S s x
  have hd := hasFDerivAt_negLog_densityRatio (fun ω => Real.sqrt s • B ω)
    Matrix.PosDef.one hH hp hp1 x
  have he := (hasFDerivAt_log_likelihood_weak B hp hp1 S hs hH x).neg
  have hL : innerSL ℝ v = -(innerSL ℝ u) := by
    simpa only [v, u, faintPosteriorError, faintPosteriorMean_eq_mixturePosteriorMean] using
      hd.fderiv.symm.trans he.fderiv
  have hnorm := congrArg (fun L : Space n →L[ℝ] ℝ => ‖L‖ ^ 2) hL
  simpa only [innerSL_apply_norm, norm_neg, u, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hs,
    EuclideanSpace.real_norm_sq_eq v, v, WithLp.ofLp_toLp] using hnorm

/-- The factor of the observation power is paid before any upper bound on
the actual posterior error is inserted. -/
theorem faint_kl_le_posteriorEnergy {p : Ω → ℝ} (B : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hH : (1 + s • S).PosDef) (hnorm : ‖1 + s • S‖ ≤ 2) :
    densityKL (faintObservationDensity p B s) (gaussianDensity (1 + s • S)) ≤
      s * densityEnergy (faintObservationDensity p B s) (faintPosteriorError p B S s) := by
  have h := HeatTransport.gaussianLogSobolev (fun ω => Real.sqrt s • B ω)
    Matrix.PosDef.one hH hp hp1
  simp_rw [faint_coordinate_score_sq B hp hp1 S hs hH] at h
  have hEq : (fun x => faintObservationDensity p B s x * (s * ‖faintPosteriorError p B S s x‖ ^ 2)) =
      (fun x => s * (faintObservationDensity p B s x * ‖faintPosteriorError p B S s x‖ ^ 2)) :=
    funext fun x => by ring
  change _ ≤ ‖1 + s • S‖ / 2 * ∫ x,
    faintObservationDensity p B s x * (s * ‖faintPosteriorError p B S s x‖ ^ 2) at h
  rw [hEq, integral_const_mul] at h
  refine h.trans ?_
  have hnonneg : 0 ≤ densityEnergy (faintObservationDensity p B s)
      (faintPosteriorError p B S s) := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (mixtureDensity_pos _ Matrix.PosDef.one hp hp1 x).le (sq_nonneg _)
  have hc : ‖1 + s • S‖ / 2 ≤ 1 := by linarith
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hs hnonneg)).trans_eq (one_mul _)

end Networks.Heat
