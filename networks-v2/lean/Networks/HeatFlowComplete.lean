import Networks.HeatFlowExperiment
import Networks.HeatFlowVertex
import Networks.HeatLocalEstimates

/-! The three heat-flow inputs to the local comparison for a centered
finite experiment. -/

noncomputable section

namespace Networks.Heat.Experiment

open Set Letters.Channel Matrix CoreScore Lupin

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

set_option maxHeartbeats 600000 in
theorem paths (i : V) (α β : ℝ) :
    LupinHeat.Paths (X.vertex i α β) (1 / 100) (physicalT l) :=
  HeatFlow.localVertex_paths (X.A i) (X.B i) (X.L i) (physicalR l) (physicalT l)
    α β (X.Z i) (X.w i) (X.w_nonneg i) X.hq.1 X.hq.2 (X.A_centered i) (X.Z_posSemidef i).isHermitian
    (fun _ hu => X.replacementNoise_posDef i hu.1)
    (fun _ hx => X.segmentNoise_posDef i hx)
    (fun _ hu => X.replacement_h0_hasDerivAt i hu.1)
    (fun _ hu => X.unitNoise_h0_hasDerivAt
      (fun ω => X.A i ω + Real.sqrt (physicalT l) • X.L i ω) hu.1)
    (fun _ hx => X.segment_h0_hasDerivAt i hx)

theorem flow_of_cross {Ccross : ℝ} (hC : 0 ≤ Ccross) (hc : X.Cross Ccross) :
    X.Flow Ccross where
  paths := X.paths
  lower := X.Vlower hC hc
  segment := X.segment

end Networks.Heat.Experiment
