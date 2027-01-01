import Networks.HeatDensityEntropy
import Networks.HeatExperiment
import Networks.HeatCrossFinite

/-! The output entropy bound for the receiver that observes both words. -/

noncomputable section

open Letters.Channel Matrix Networks.CoreScore
open scoped BigOperators

namespace Networks.Heat.Experiment

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

theorem d_nonneg (i : V) : 0 ≤ X.d i := by
  have hR : (1 + X.C i + X.S₂ i).PosDef :=
    (PosDef.one.add_posSemidef (X.hC i)).add_posSemidef (X.hS i)
  simpa only [Experiment.d, dLoss, Experiment.C, Experiment.S₂, sub_zero] using
    mixtureDensity_gaussian_KL_nonneg (fun ω => X.A i ω + X.B i ω) 0 PosDef.one
      hR X.hq.1 X.hq.2

theorem e_nonneg (i : V) : 0 ≤ X.e i := by
  have hR : (1 + X.C i).PosDef := PosDef.one.add_posSemidef (X.hC i)
  simpa only [Experiment.e, eLoss, Experiment.C, sub_zero] using
    mixtureDensity_gaussian_KL_nonneg (X.A i) 0 PosDef.one hR X.hq.1 X.hq.2

/-- The covariance correction equals twice the mixed trace against the Gaussian precision. -/
theorem output_eq (i : V) (α β : ℝ) :
    let v := X.vertex i α β
    v.hY = v.logY - 2 * v.d +
      2 * crossAverage X.q (X.A i) (fun ω => ((1 + X.C i + X.S₂ i)⁻¹).toEuclideanLin (X.B i ω)) := by
  let R := 1 + X.C i + X.S₂ i
  have hR : R.PosDef := (PosDef.one.add_posSemidef (X.hC i)).add_posSemidef (X.hS i)
  have hc : mean X.q (fun ω => X.A i ω + X.B i ω) = 0 := by
    have hA (j : Fin n) : ∑ ω, X.q ω * X.A i ω j = 0 := by
      simpa only [mean_apply, PiLp.zero_apply] using congrArg (fun y : Space n => y j) (X.A_centered i)
    have hB (j : Fin n) : ∑ ω, X.q ω * X.B i ω j = 0 := by
      simpa only [mean_apply, PiLp.zero_apply] using congrArg (fun y : Space n => y j) (X.B_centered i)
    ext j
    simp only [mean_apply, PiLp.add_apply, PiLp.zero_apply, mul_add, Finset.sum_add_distrib, hA, hB,
      add_zero]
  have htrace : (R⁻¹ * (covariance X.q (fun ω => X.A i ω + X.B i ω) + 1 - R)).trace =
      2 * crossAverage X.q (X.A i) (fun ω => (R⁻¹).toEuclideanLin (X.B i ω)) := by
    have hmatrix : covariance X.q (fun ω => X.A i ω + X.B i ω) + 1 - R =
        covariance X.q (fun ω => X.A i ω + X.B i ω) - X.C i - X.S₂ i := by
      unfold R
      abel
    rw [hmatrix]
    have hcenterA : center X.q (X.A i) = X.A i := by
      funext ω
      simp only [center, X.A_centered i, sub_zero]
    have hcenterB : center X.q (X.B i) = X.B i := by
      funext ω
      simp only [center, X.B_centered i, sub_zero]
    simpa only [Experiment.C, Experiment.S₂, hcenterA, hcenterB] using
      trace_mul_covariance_add_cross X.q (X.A i) (X.B i) R⁻¹ hR.inv.isHermitian
  have hr := heat_reference (fun ω => X.A i ω + X.B i ω) PosDef.one hR X.hq.1 X.hq.2 hc
  rw [htrace] at hr
  change h0 (mixtureDensity X.q (fun ω => X.A i ω + X.B i ω) 1) = Real.log R.det -
    2 * densityKL (mixtureDensity X.q (fun ω => X.A i ω + X.B i ω) 1) (gaussianDensity R) +
      2 * crossAverage X.q (X.A i) (fun ω => (R⁻¹).toEuclideanLin (X.B i ω))
  rw [hr]
  ring

theorem output_le (i : V) (α β K : ℝ)
    (hcross : |crossAverage X.q (X.A i)
        (fun ω => ((1 + X.C i + X.S₂ i)⁻¹).toEuclideanLin (X.B i ω))| ≤ K * ε * X.Fstar i) :
    let v := X.vertex i α β
    v.hY ≤ v.logY - 2 * v.d + (2 * K) * ε * X.Fstar i := by
  dsimp only
  rw [X.output_eq i α β]
  have h := (le_abs_self _).trans hcross
  linarith only [h]

end Networks.Heat.Experiment
