import Networks.HeatFaintLSI
import Networks.HeatFaintMeanBoundWeak
import Networks.HeatDensityOutput
import Networks.HeatCrossResolvent

/-! The individual weak-observation bound from the retained joint
divergence, using the physical prediction and the Gaussian score. -/

noncomputable section

namespace Networks.Heat.Experiment

open Letters.Channel Matrix MeasureTheory ProbabilityTheory InformationTheory CoreScore Lupin HeatFlow
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T)

private theorem weakReference_bounds {S : CovMatrix n} (hS : S.PosSemidef)
    (hcap : S ≤ (1 / 10 : ℝ) • 1) {s : ℝ} (hs : 0 ≤ s) (hs6 : s ≤ 1 / 6) :
    (1 + s • S).PosDef ∧ ‖1 + s • S‖ ≤ 2 := by
  let V : CovMatrix n := 1 + s • S
  have he : V.PosDef := PosDef.one.add_posSemidef (hS.smul hs)
  have hc : ((1 / 10 : ℝ) • (1 : CovMatrix n) - S).PosSemidef := Matrix.le_iff.mp hcap
  have hsI : 0 ≤ 1 - s * (1 / 10) := by linarith
  have hp := ((PosSemidef.one (n := Fin n) (R := ℝ)).smul hsI).add (hc.smul hs)
  have hEq : (2 : ℝ) • (1 : CovMatrix n) - V =
      (1 - s * (1 / 10)) • (1 : CovMatrix n) + s • ((1 / 10 : ℝ) • 1 - S) := by
    dsimp only [V]
    rw [two_smul, sub_smul, one_smul, smul_sub, smul_smul]
    abel
  have horder : V ≤ (2 : ℝ) • (1 : CovMatrix n) := Matrix.le_iff.mpr (hEq.symm ▸ hp)
  exact ⟨he, cross_opNorm_le_of_psd_le_smul_one (by norm_num : (0 : ℝ) ≤ 2) he.posSemidef horder⟩

/-- Use the joint KL budget with the weak observation in the first
coordinate. The reference conditional is the joint Gaussian regression. -/
theorem faintB_of_reverse_joint_budget {K : ℝ} (hK : 0 ≤ K) (i : V) {s : ℝ}
    (hs : 0 < s) (hs6 : s ≤ 1 / 6)
    (η : Kernel (Space n) (Space n)) [IsMarkovKernel η]
    {H : CovMatrix n} (hH : H.PosSemidef) (hnorm : ‖H‖ ≤ 5)
    (hη : ∀ x, η x = multivariateGaussian
      ((1 - 3 * s) • gaussianBPosterior (spectralCap (1 / 10) (X.hS i)) s x +
        (3 * Real.sqrt s) • x) H)
    (hA : densityEnergy (faintObservationDensity X.q (X.B i) s)
      (faintPosteriorMean X.q (X.B i) (X.A i) s) ≤ 288 * (X.d i + X.w i + X.D i))
    (hJoint : klDiv
      (densityMeasure (faintObservationDensity X.q (X.B i) s) ⊗ₘ
        faintAuxKernel X.q (X.A i) (X.B i) s)
      (multivariateGaussian 0 (1 + s • spectralCap (1 / 10) (X.hS i)) ⊗ₘ η) ≤
        ENNReal.ofReal (K * (X.d i + X.w i + s * X.e i + X.D i))) :
    densityKL (faintObservationDensity X.q (X.B i) s)
      (gaussianDensity (1 + s • spectralCap (1 / 10) (X.hS i))) ≤
        (8 * (10 * K + 288)) * (s * (X.d i + X.w i + s * X.e i + X.D i)) := by
  let S := spectralCap (1 / 10) (X.hS i)
  let μ := densityMeasure (faintObservationDensity X.q (X.B i) s)
  let ν := multivariateGaussian (0 : Space n) (1 + s • S)
  let J := klDiv (μ ⊗ₘ faintAuxKernel X.q (X.A i) (X.B i) s) (ν ⊗ₘ η)
  let budget := X.d i + X.w i + s * X.e i + X.D i
  let f := faintObservationDensity X.q (X.B i) s
  have hfin : J ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJoint
  have hcost : 0 ≤ K * budget := by
    dsimp [budget]
    have := X.d_nonneg i
    have := X.e_nonneg i
    have := (show 0 ≤ X.w i from spectralExcess_nonneg _ _)
    have := X.D_nonneg i
    positivity
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJoint
  rw [ENNReal.toReal_ofReal hcost] at hReal
  have hmean := faint_aux_mean_sq_le_joint_kl (X.A i) (X.B i) X.hq.1 X.hq.2 S
    hs.le (by linarith) ν η hH (by norm_num : (0 : ℝ) < 5)
    (fun v => (HeatTransport.covariance_form_le_opNorm H v).trans
      (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))) hη hfin
  have hpost := faintPosteriorEnergy_le X.hq.1 X.hq.2 (X.A i) (X.B i) S hs6
    (faintAuxiliaryError_integrable (X.A i) (X.B i) X.hq.1 X.hq.2 S s)
    (faintPosteriorMean_integrable (X.B i) (X.A i) X.hq.1 X.hq.2 s)
    (faintPosteriorError_integrable (X.B i) X.hq.1 X.hq.2 S s).aestronglyMeasurable
  obtain ⟨hV, hnormV⟩ := weakReference_bounds
    (spectralCap_posSemidef (by norm_num : (0 : ℝ) ≤ 1 / 10) (X.hS i))
    (Matrix.le_iff.mpr (spectralCap_le_identity _ (X.hS i))) hs.le hs6
  have hlsi := faint_kl_le_posteriorEnergy (X.B i) X.hq.1 X.hq.2 S hs.le hV hnormV
  have haux : densityEnergy f (faintAuxiliaryError X.q (X.A i) (X.B i) S s) ≤
      10 * (K * budget) := by
    norm_num at hmean
    exact hmean.trans (mul_le_mul_of_nonneg_left hReal (by norm_num : (0 : ℝ) ≤ 10))
  have hAs : densityEnergy f (faintPosteriorMean X.q (X.B i) (X.A i) s) ≤ 288 * budget :=
    hA.trans (mul_le_mul_of_nonneg_left (by
      have hse := mul_nonneg hs.le (X.e_nonneg i)
      dsimp [budget]
      linarith) (by norm_num))
  refine hlsi.trans ?_
  have hbound : densityEnergy f (faintPosteriorError X.q (X.B i) S s) ≤
      8 * (10 * K + 288) * budget := by
    have hadd := add_le_add haux hAs
    change densityEnergy f (faintPosteriorError X.q (X.B i) S s) ≤
      8 * (densityEnergy f (faintAuxiliaryError X.q (X.A i) (X.B i) S s) +
        densityEnergy f (faintPosteriorMean X.q (X.B i) (X.A i) s)) at hpost
    linarith only [hpost, hadd]
  exact (mul_le_mul_of_nonneg_left hbound hs.le).trans_eq (by ring)

end Networks.Heat.Experiment
