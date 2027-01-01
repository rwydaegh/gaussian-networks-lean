import Networks.HeatFaintBExperiment
import Networks.HeatSplit
import Networks.HeatPredictExperiment

/-! The weak-observation estimate for the actual interfering sum. -/

noncomputable section

namespace Networks.Heat.Experiment

open CoreScore Lupin

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T)

/-- The non-noisy conditioning word bounds the predictable part of A
for every weak Gaussian observation of B. -/
theorem faint_A_energy_le (i : V) (s : ℝ) :
    densityEnergy (faintObservationDensity X.q (X.B i) s)
      (faintPosteriorMean X.q (X.B i) (X.A i) s) ≤
        288 * (X.d i + X.w i + X.D i) := by
  have h := (faintPosteriorMean_sq_le X.hq.1 X.hq.2
    (fun ω : X.Atom => ω (i,true)) (X.emit (i,true)) (X.A i) s).2
  have hσ : sigma ε l T ^ 2 ≤ 1 := by
    have hu := X.reg.sigma_eps.trans (X.reg.eps_milli.trans (by norm_num : (1 / 1000 : ℝ) ≤ 1))
    simpa only [one_pow] using (sq_le_sq₀ X.reg.sigma_pos.le (by norm_num)).mpr hu
  have hpred := X.predictedL2_A_given_B_sq i
  have h₁ := mul_le_mul_of_nonneg_right hσ
    (add_nonneg (X.d_nonneg i) ((show 0 ≤ X.w i from spectralExcess_nonneg _ _)))
  have h₂ : 288 * (sigma ε l T ^ 2 * (X.d i + X.w i) + X.D i) ≤
      288 * (X.d i + X.w i + X.D i) := by linarith
  exact h.trans (hpred.trans h₂)

/-- The individual heat-B estimate. -/
theorem faintB : X.FaintB 6944 :=
  X.faintB_of_predictable_A X.faint_A_energy_le

/-- The heat-faint estimate with a constant depending only on the degree bound. -/
theorem faint : X.Faint (Split.faintCost Δ 6944) :=
  X.faint_of_faintB (by norm_num) X.faintB

end Networks.Heat.Experiment
