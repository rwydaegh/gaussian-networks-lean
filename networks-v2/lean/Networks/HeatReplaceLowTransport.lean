import Networks.HeatReplaceInformation
import Networks.HeatReplaceLowTransportKernel

/-! The second transport bound for the actual finite receiver experiment. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix
open Networks.CoreScore Networks.Lupin
open scoped ENNReal Classical Matrix.Norms.L2Operator

namespace Networks.Heat.Experiment

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {link : Links}
variable (X : Experiment V n Δ ε link T)

open Resample LupinDiscrete

/-- After resampling, the original Gaussian marginal can be coupled to a copy
independent of the resampled labels. The original law of the whole experiment
is the first marginal of the extension. -/
theorem low_copy_gaussian_transport (i : V) {m : ℕ} {U : Type*} [MeasurableSpace U]
    (ν : X.Rest i → Measure U) [∀ z, IsProbabilityMeasure (ν z)]
    {g : U → Space n} (hg : Measurable g)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hG : (wordNoiseLaw X.q (X.rest i) ν).map (fun y => g y.2) =
      multivariateGaussian 0 H) :
    let M := copyNoiseLaw m X.q (fun x => x (i, false)) (X.rest i) ν
    ∃ η : Measure (((X.Rest i × (Fin m → Alphabet X.S (i, false))) × U) × Space n),
      IsProbabilityMeasure η ∧ η.map Prod.fst = M ∧
      η.map (fun y => (y.1.1.2, y.2)) =
        (M.map fun y => y.1.2).prod (multivariateGaussian 0 H) ∧
      Integrable (fun y => ‖g y.1.2 - y.2‖ ^ 2) η ∧
      (∫ y, ‖g y.1.2 - y.2‖ ^ 2 ∂η) ≤ 2 * ‖H‖ * ((m : ℝ) * X.D i) := by
  let M := copyNoiseLaw m X.q (fun x => x (i, false)) (X.rest i) ν
  have hMarg : M.map (fun y => g y.2) = multivariateGaussian 0 H := by
    change M.map (g ∘ Prod.snd) = _
    rw [← Measure.map_map hg measurable_snd, show M.map Prod.snd =
      (wordNoiseLaw X.q (X.rest i) ν).map Prod.snd from
      copyNoiseLaw_map_ambient m X.q X.hq.1 _ (measurable_of_finite (X.rest i)) ν,
      Measure.map_map hg measurable_snd]
    exact hG
  apply copyNoiseLaw_gaussian_transport X.hq (fun x => x (i, false)) (X.rest i) ν hg hH
    (mul_nonneg (Nat.cast_nonneg m) (X.D_nonneg i))
  dsimp only
  rw [← hMarg]
  exact X.local_A_copyNoise_information_le i ν hg

end Networks.Heat.Experiment
