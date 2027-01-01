import Networks.HeatFaintB
import Networks.HeatFaintChain
import Networks.HeatFaintMarginal
import Networks.HeatFaintRegressionReference
import Networks.HeatFaintReverseReference
import Networks.HeatShiftExperiment
import Networks.HeatSplitForward
import Networks.HeatSplitSwap

/-! The individual weak-observation estimate for the actual finite posterior. -/

noncomputable section

namespace Networks.Heat.Experiment

open Letters.Channel Matrix MeasureTheory ProbabilityTheory InformationTheory CoreScore Lupin HeatFlow
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T)

private theorem warmBW_budget (i : V) :
    klDiv (smoothFirst (multivariateGaussian 0 ((3 : ℝ) • 1)) (X.bwLaw i))
      ((multivariateGaussian 0 (X.warmBRefCov i)).prod (multivariateGaussian 0 (X.wRefCov i))) ≤
        ENNReal.ofReal (7 * (X.d i + X.w i + X.e i + X.D i)) := by
  have hd := X.d_nonneg i
  have hw := (show 0 ≤ X.w i from spectralExcess_nonneg _ _)
  have he := X.e_nonneg i
  have hD := X.D_nonneg i
  refine (X.warmBW_reference_le i).trans ?_
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ X.e i + 2 * X.w i) hD,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 11 / 10),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ X.d i + 2 * X.w i) (by positivity),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ X.d i + 2 * X.w i +
      11 / 10 * (X.e i + 2 * X.w i + X.D i)) (by positivity),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ X.d i + 2 * X.w i +
      11 / 10 * (X.e i + 2 * X.w i + X.D i) + (X.e i + 2 * X.w i)) hD]
  apply ENNReal.ofReal_le_ofReal
  linarith

set_option maxHeartbeats 2000000 in
/-- The extra observation power on e in the individual estimate (heat-B). -/
theorem faintB_of_predictable_A
    (hpredict : ∀ (i : V) (s : ℝ), densityEnergy (faintObservationDensity X.q (X.B i) s)
      (faintPosteriorMean X.q (X.B i) (X.A i) s) ≤ 288 * (X.d i + X.w i + X.D i)) :
    X.FaintB 6944 := by
  intro i s hs hs6
  let C := spectralCap (1 / 10) (X.hC i)
  let S := spectralCap (1 / 10) (X.hS i)
  let R : CovMatrix n := (3 : ℝ) • 1 + S
  let U : CovMatrix n := 1 + C
  let V₁ : CovMatrix n := 1 + s • S
  let H₁ := faintForwardCovariance R U
  let H₂ := faintReverseCovariance R U V₁ s
  have hC : C.PosSemidef := spectralCap_posSemidef (by norm_num) (X.hC i)
  have hS : S.PosSemidef := spectralCap_posSemidef (by norm_num) (X.hS i)
  have hCle : C ≤ (1 / 10 : ℝ) • 1 := Matrix.le_iff.mpr (spectralCap_le_identity _ (X.hC i))
  have hSle : S ≤ (1 / 10 : ℝ) • 1 := Matrix.le_iff.mpr (spectralCap_le_identity _ (X.hS i))
  have hR : R.PosDef := (PosDef.one.smul (by norm_num : (0 : ℝ) < 3)).add_posSemidef hS
  have hU : U.PosDef := PosDef.one.add_posSemidef hC
  have hV : V₁.PosDef := PosDef.one.add_posSemidef (hS.smul hs.le)
  have hs3 : 3 * s ≤ 1 := by linarith
  obtain ⟨hH₁, hnorm₁⟩ := faintForwardCovariance_bounds hC hS hSle
  obtain ⟨hH₂, hnorm₂⟩ := faintReverseCovariance_bounds hC hS hCle hSle hs hs3
  let G₁ := multivariateGaussian (0 : Space n) R
  let G₂ := multivariateGaussian (0 : Space n) U
  let μ := faintRetainedMeasure X.q (X.A i) (X.B i)
  let ν := faintRetainedReference C S
  let m₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) (R * (R + U)⁻¹)
  let m₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) ((Real.sqrt s • R) * V₁⁻¹)
  let η₁ := gaussianAffineKernel m₁ H₁
  let η₂ := gaussianAffineKernel m₂ H₂
  let J := Split.forward X.q (X.A i) (X.B i)
  let _ : IsProbabilityMeasure J := Split.forward_probability X.hq _ _
  let κ := J.condKernel
  let _ : IsProbabilityMeasure μ := Split.retained_probability X.hq _ _
  let _ : IsFiniteMeasure ν := by unfold ν faintRetainedReference; infer_instance
  let _ : IsMarkovKernel η₁ := isMarkovKernel_gaussianAffineKernel m₁.continuous.measurable hH₁
  let _ : IsMarkovKernel η₂ := isMarkovKernel_gaussianAffineKernel m₂.continuous.measurable hH₂
  have hLaw₁ : HasLaw Prod.fst G₁ (G₁.prod G₂) :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hLaw₂ : HasLaw Prod.snd G₂ (G₁.prod G₂) :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hIndep : IndepFun Prod.fst Prod.snd (G₁.prod G₂) :=
    indepFun_prod measurable_id measurable_id
  have hForwardRef :
      (G₁.prod G₂).map (fun p => (p.1 + p.2, p.1)) = ν ⊗ₘ η₁ :=
    faintReference_forward hR.posSemidef hU.posSemidef
      (hR.add_posSemidef hU.posSemidef) hH₁ measurable_fst measurable_snd hIndep hLaw₁ hLaw₂
  have hForward : μ ⊗ₘ κ = J := Split.forward_eq X.hq _ _
  have hBefore : klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η₁) ≤
      ENNReal.ofReal (7 * (X.d i + X.w i + X.e i + X.D i)) := by
    rw [hForward, ← hForwardRef]
    refine (klDiv_map_le (smoothFirst
      (multivariateGaussian (0 : Space n) ((3 : ℝ) • 1)) (X.bwLaw i))
      (G₁.prod G₂) (by fun_prop : Measurable (fun p : Space n × Space n => (p.1 + p.2, p.1)))).trans ?_
    exact X.warmBW_budget i
  have hFirst := X.faintRetained_kl_budget i
  have hAfter := faint_joint_kl_budget μ ν κ η₁ m₁ hH₁
    (gaussianAffineKernel_apply m₁.continuous.measurable hH₁)
    (hnorm₁.trans (by norm_num : (31 / 10 : ℝ) ≤ 4)) hs.le hs6
    (X.d_nonneg i) ((show 0 ≤ X.w i from spectralExcess_nonneg _ _))
    (X.e_nonneg i) (X.D_nonneg i) (by norm_num : (0 : ℝ) ≤ 7)
    hFirst hBefore
  have hReverseRef := Split.gain_swap_of_forward ν η₁ (1 - 3 * s) (Real.sqrt s)
    (G₁.prod G₂) hForwardRef.symm
  rw [faintReference_reverse hR.posSemidef hU.posSemidef hS rfl hs.le hs3 hH₂] at hReverseRef
  have hReverse := Split.forward_gain X.hq (X.A i) (X.B i) hs.le hs3
  change klDiv ((μ ⊗ₘ (faintGainKernel (1 - 3 * s) (Real.sqrt s) ∘ₖ κ)).map Prod.swap)
    ((ν ⊗ₘ (faintGainKernel (1 - 3 * s) (Real.sqrt s) ∘ₖ η₁)).map Prod.swap) ≤ _ at hAfter
  rw [hReverseRef] at hAfter
  change klDiv
    ((faintRetainedMeasure X.q (X.A i) (X.B i) ⊗ₘ
      (faintGainKernel (1 - 3 * s) (Real.sqrt s) ∘ₖ (Split.forward X.q (X.A i) (X.B i)).condKernel)).map Prod.swap)
    (multivariateGaussian 0 V₁ ⊗ₘ η₂) ≤ _ at hAfter
  rw [hReverse] at hAfter
  have hMeans (x : Space n) : η₂ x = multivariateGaussian
      ((1 - 3 * s) • gaussianBPosterior S s x + (3 * Real.sqrt s) • x) H₂ := by
    rw [show η₂ x = _ from gaussianAffineKernel_apply m₂.continuous.measurable hH₂ x]
    exact congrArg (fun m => multivariateGaussian m H₂) (gaussianAuxiliaryMean_eq S hs.le hV x)
  have hFinal := X.faintB_of_reverse_joint_budget
    (by norm_num : (0 : ℝ) ≤ 2 + 8 * 7) i hs hs6 η₂ hH₂.posSemidef
    (hnorm₂.trans (by norm_num : (21 / 5 : ℝ) ≤ 5)) hMeans (hpredict i s) hAfter
  norm_num at hFinal
  exact hFinal

end Networks.Heat.Experiment
