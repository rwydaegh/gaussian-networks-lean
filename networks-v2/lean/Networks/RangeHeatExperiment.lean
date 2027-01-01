import Networks.RangeHeatCenter
import Networks.RangeHeatDecompose
import Networks.HeatDensityMoments

/-! Conditional Bessel and residual-pair estimates in the replacement experiment. -/

noncomputable section
namespace Networks.HeatReplace
open MeasureTheory ProbabilityTheory Letters Letters.Channel Matrix Heat HeatFlow
open HeatPosterior Posterior CoreScore Lupin LupinDiscrete
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Classical

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T) (i : V)

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)

private theorem reference_second (u : ℝ)
    (hH : (replacementNoise (physicalR l) (physicalT l) (X.Z i) u).PosDef) :
    let H := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
    let K := (physicalR l + u) • 1 + X.C i + physicalT l • X.Z i
    K.PosDef ∧ ∀ j k : Fin n,
      (∫ y : E, mixtureDensity X.q (X.A i) H y * y j * y k) = K j k := by
  intro H K
  have he : K = H + Heat.covariance X.q (X.A i) := by
    change (physicalR l + u) • 1 + X.C i + physicalT l • X.Z i =
      (physicalR l + u) • 1 + physicalT l • X.Z i + X.C i
    abel
  rw [he]
  refine ⟨hH.add_posSemidef (covariance_posSemidef X.q (X.A i) X.hq.1), fun j k => ?_⟩
  simpa only [H, mul_assoc, Matrix.add_apply, add_comm] using
    mixtureDensity_second_moment (X.A i) hH X.hq.2 (X.A_centered i) j k

set_option maxHeartbeats 1500000 in
theorem experiment_centered_bessel (α β u : ℝ) (hu : 0 ≤ u) :
    let H := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
    let g : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
    (∑ a, marginal g X.q a * froSq
      (meanScoreDerivative X.q (X.A i) H (X.emit (i,false) a) - fisher X.q (X.A i) H)) ≤
      2 * (X.vertex i α β).j u := by
  intro H g
  have hsc : (1 / 2 : ℝ) ≤ physicalR l + u := by linarith only [X.reg.r_lo, hu]
  have hI : (1 : CovMatrix n).PosDef := PosDef.one
  have hZ : (X.Z i).PosSemidef := spectralCap_posSemidef (by norm_num) (X.hH i)
  have hhalf : (1 / 2 : ℝ) • (1 : CovMatrix n) ≤ H :=
    (smul_le_smul_of_nonneg_right hsc hI.posSemidef.nonneg).trans
      (le_add_of_nonneg_right (hZ.smul X.reg.links.t_pos.le).nonneg)
  have hH : H.PosDef := (hI.smul (by linarith only [hsc])).add_posSemidef
    (hZ.smul X.reg.links.t_pos.le)
  obtain ⟨hK,hcov⟩ := reference_second X i u hH
  exact marginal_centered_bessel (X.A i) hH X.hq.1 X.hq.2 g (X.emit (i,false))
    (fun _ => rfl) hK hcov (Matrix.le_iff.mp hhalf)

set_option maxHeartbeats 1500000 in
theorem experiment_scoreResidual_pair (α β u : ℝ)
    (hH : (replacementNoise (physicalR l) (physicalT l) (X.Z i) u).PosDef)
    {S : Type*} [MeasurableSpace S] (μ : Alphabet X.S (i,false) → Measure S)
    (hμ : ∀ a, 0 < marginal (fun ω : X.Atom => ω (i,false)) X.q a → IsProbabilityMeasure (μ a))
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    {Y D : Alphabet X.S (i,false) → S → E}
    (hY : ∀ a, 0 < marginal (fun ω : X.Atom => ω (i,false)) X.q a →
      MeasurePreserving (Y a) (μ a) γ)
    (hD : ∀ a, 0 < marginal (fun ω : X.Atom => ω (i,false)) X.q a → MemLp (D a) 2 (μ a)) :
    let g : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
    let K := (physicalR l + u) • 1 + X.C i + physicalT l • X.Z i
    |∑ a, marginal g X.q a * ∫ q, ⟪D a q.1, scoreResidual X.q (X.A i) hH K⁻¹
        (X.emit (i,false) a) (t • Y a q.1 + Real.sqrt (1 - t ^ 2) • q.2)⟫ ∂(μ a).prod γ| ≤
      t ^ 2 * Real.sqrt (∑ a, marginal g X.q a * ∫ q, ‖D a q‖ ^ 2 ∂μ a) *
        Real.sqrt ((X.vertex i α β).j u) := by
  intro g K
  obtain ⟨hK,hcov⟩ := reference_second X i u hH
  exact marginal_scoreResidual_pair (X.A i) hH X.hq.1 X.hq.2 hK hcov g (X.emit (i,false))
    (fun _ => rfl) μ hμ ht ht1 hY hD

end Networks.HeatReplace

#print axioms Networks.HeatReplace.experiment_centered_bessel
#print axioms Networks.HeatReplace.experiment_scoreResidual_pair

