import Networks.HeatCrossExperiment
import Networks.HeatPredictNeighborhood

/-! The neighborhood prediction estimate supplies the experiment's Gaussian cross bounds. -/

noncomputable section

namespace Networks.Heat.Experiment

open CoreScore

variable {V : Type} [Fintype V] [DecidableEq V]
variable {n Δ : ℕ} {ε T : ℝ} {link : Links}

/-- The experiment's three cross terms have one constant depending only on the degree. -/
theorem cross_bound (X : Experiment V n Δ ε link T) :
    X.Cross (41760 * ((Δ : ℝ) + 2)) := by
  have hp : X.CrossPredictions (12 * ((Δ : ℝ) + 2)) :=
    fun i => X.predictedL2_neighborhood_each i
  have h := X.cross_of_predictions (by positivity) hp
  have hC : (3480 : ℝ) * (12 * ((Δ : ℝ) + 2)) = 41760 * ((Δ : ℝ) + 2) := by ring
  rwa [hC] at h

end Networks.Heat.Experiment
