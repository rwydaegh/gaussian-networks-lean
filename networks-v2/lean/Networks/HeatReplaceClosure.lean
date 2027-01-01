import Networks.HeatReplaceCollected
import Networks.HeatReplacePairChange
import Networks.HeatReplacePairLow
import Networks.HeatReplacePairHigh

/-! The spectral split and the replacement on the physical coupling. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Matrix Letters.Channel
open Heat HeatFlow LupinDiscrete CoreScore Lupin Set Posterior

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    {X : Experiment V n Δ ε l T} {i : V} {C : ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Pair.pointwise_of_residual (P : Pair X i C) (hC : 0 ≤ C) (hf : X.Faint C)
    (α β u : ℝ) (hu : u ∈ Icc 0 ((1 / 100) * physicalT l))
    (hres : P.ResidualBound α β u (X.replacementNoise_posDef i hu.1)) :
    let v := X.vertex i α β
    v.V u - v.U u ≤ 20 * pairingCost Δ C *
      (ε * X.Fstar i + Real.sqrt (ε * physicalT l * X.Fstar i * v.j u)) := by
  let Ω := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
  let j := (X.vertex i α β).j u
  let M := fun a => meanScoreDerivative X.q (X.A i) Ω (X.emit (i,false) a) - fisher X.q (X.A i) Ω
  have hΩ : Ω.PosDef := X.replacementNoise_posDef i hu.1
  have hj : 0 ≤ j := (X.paths i α β).jnonneg u hu
  have hM : ∀ a, (M a).IsHermitian := fun a =>
    centered_score_hermitian (X.A i) hΩ X.hq.1 X.hq.2 (X.emit (i,false) a)
  have he : (∑ a, marginal (fun ω : X.Atom => ω (i,false)) X.q a * froSq (M a)) ≤ 2 * j :=
    experiment_centered_bessel X i α β u hu.1
  exact P.pointwise_of_linear_parts hC α β u hu hΩ hres hM
    (P.high_linear_le hC hf hj hM he)
    (P.centeredLow_change_le hC hM he)
    (P.low_resampled_le hC M hM j hj he)

/-- Conditional expectation over the two independent Gaussian pads gives
the remaining second-order Hermite estimate. -/
def ResidualEstimates : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    {X : Experiment V n Δ ε l T} {i : V} {C : ℝ} (P : Pair X i C), 0 ≤ C →
    ∀ α β u : ℝ, ∀ hu : u ∈ Icc 0 ((1 / 100) * physicalT l),
      P.ResidualBound α β u (X.replacementNoise_posDef i hu.1)

theorem replacement_of_residual (h : ResidualEstimates) : ReplacementEstimates := by
  intro Δ _
  let C := Split.faintCost Δ 6944
  have hC : 0 ≤ C := (Split.faintCost_pos Δ (by norm_num)).le
  refine ⟨20 * pairingCost Δ C, mul_nonneg (by norm_num) (pairingCost_nonneg Δ hC), ?_⟩
  intro V _ _ n ε l T X i α β u hu
  obtain ⟨P⟩ := exists_pair X i hC X.faint
  exact P.pointwise_of_residual hC X.faint α β u hu (h P hC α β u hu)

theorem comparison_of_residual (h : ResidualEstimates) : Comparison :=
  comparison_of_replacement (replacement_of_residual h)

end Networks.HeatReplace
