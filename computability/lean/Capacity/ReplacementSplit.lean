import Capacity.NoiseComparison
import Capacity.Reduction
import Mathlib.MeasureTheory.Group.Convolution

/-! Padding a noise law by an independent Gaussian preserves its excess
covariance and can only decrease its relative entropy to the padded Gaussian. -/

noncomputable section

namespace Capacity.Replacement

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open Letters.Channel (Space)
open scoped ENNReal MatrixOrder RealInnerProductSpace

variable {n : ℕ}

theorem gaussian_conv (J K : Sq n) (hJ : J.PosSemidef) (hK : K.PosSemidef) :
    multivariateGaussian 0 J ∗ multivariateGaussian 0 K = multivariateGaussian 0 (J + K) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_multivariateGaussian hJ, charFun_multivariateGaussian hK,
    charFun_multivariateGaussian (hJ.add hK), ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, add_mulVec, dotProduct_add,
    Complex.ofReal_add]
  congr 1
  ring

private theorem covarianceMatrix_apply {μ : Measure (Space n)} [IsProbabilityMeasure μ]
    (hm : MemLp id 2 μ) (i j : Fin n) :
    NoiseComparison.covarianceMatrix μ i j =
      cov[(fun z : Space n => z i), (fun z : Space n => z j); μ] := by
  rw [NoiseComparison.covarianceMatrix, covarianceBilin_apply_eq_cov hm]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]

private theorem pad_moments (ν : Measure (Space n)) [IsProbabilityMeasure ν]
    (K : Sq n) (hK : K.PosSemidef) (hm : MemLp id 2 ν) (hc : ∫ z, z ∂ν = 0) :
    MemLp id 2 (ν ∗ multivariateGaussian 0 K) ∧
      (∫ z, z ∂(ν ∗ multivariateGaussian 0 K)) = 0 ∧
      NoiseComparison.covarianceMatrix (ν ∗ multivariateGaussian 0 K) =
        NoiseComparison.covarianceMatrix ν + K := by
  let G := multivariateGaussian 0 K
  let P := ν.prod G
  let s := fun z : Space n × Space n => z.1 + z.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hG : MemLp id 2 G := IsGaussian.memLp_two_id
  have hfst : MeasurePreserving (Prod.fst : Space n × Space n → Space n) P ν :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Space n × Space n → Space n) P G :=
    measurePreserving_snd
  have hfstLp : MemLp (Prod.fst : Space n × Space n → Space n) 2 P :=
    hm.comp_measurePreserving hfst
  have hsndLp : MemLp (Prod.snd : Space n × Space n → Space n) 2 P :=
    hG.comp_measurePreserving hsnd
  have hmem : MemLp id 2 (ν ∗ G) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hs.aemeasurable).2
      (hfstLp.add hsndLp)
  refine ⟨hmem, ?_, ?_⟩
  · change ∫ z, id z ∂(P.map s) = 0
    rw [integral_map hs.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ z, z.1 + z.2 ∂P) = 0
    rw [integral_add (hfstLp.integrable (by norm_num)) (hsndLp.integrable (by norm_num))]
    have h₁ : (∫ z, z.1 ∂P) = ∫ z, z ∂ν :=
      (show HasLaw (Prod.fst : Space n × Space n → Space n) ν P from
        ⟨hfst.measurable.aemeasurable, hfst.map_eq⟩).integral_eq
    have h₂ : (∫ z, z.2 ∂P) = ∫ z, z ∂G :=
      (show HasLaw (Prod.snd : Space n × Space n → Space n) G P from
        ⟨hsnd.measurable.aemeasurable, hsnd.map_eq⟩).integral_eq
    rw [h₁, h₂, hc]
    simp [G]
  · ext i j
    rw [covarianceMatrix_apply hmem, Matrix.add_apply, covarianceMatrix_apply hm]
    let c (k : Fin n) := fun z : Space n => z k
    let x (k : Fin n) := c k ∘ (Prod.fst : Space n × Space n → Space n)
    let y (k : Fin n) := c k ∘ (Prod.snd : Space n × Space n → Space n)
    have hcoord (k : Fin n) : Measurable (c k) := by
      exact (EuclideanSpace.proj k : Space n →L[ℝ] ℝ).continuous.measurable
    have hx (k : Fin n) : MemLp (x k) 2 P :=
      hfstLp.continuousLinearMap_comp (EuclideanSpace.proj k : Space n →L[ℝ] ℝ)
    have hy (k : Fin n) : MemLp (y k) 2 P :=
      hsndLp.continuousLinearMap_comp (EuclideanSpace.proj k : Space n →L[ℝ] ℝ)
    change cov[c i, c j; P.map s] = cov[c i, c j; ν] + K i j
    rw [covariance_map (hcoord i).aestronglyMeasurable (hcoord j).aestronglyMeasurable hs.aemeasurable]
    change cov[x i + y i, x j + y j; P] = _
    have hxy (k l : Fin n) : cov[x k, y l; P] = 0 :=
      (indepFun_prod (hcoord k) (hcoord l)).covariance_eq_zero (hx k) (hy l)
    have hxx : cov[x i, x j; P] = cov[c i, c j; ν] :=
      (show HasLaw (Prod.fst : Space n × Space n → Space n) ν P from
        ⟨hfst.measurable.aemeasurable, hfst.map_eq⟩).covariance_comp
        (hcoord i).aemeasurable (hcoord j).aemeasurable
    have hyy : cov[y i, y j; P] = K i j := by
      calc
        _ = cov[c i, c j; G] :=
          (show HasLaw (Prod.snd : Space n × Space n → Space n) G P from
            ⟨hsnd.measurable.aemeasurable, hsnd.map_eq⟩).covariance_comp
            (hcoord i).aemeasurable (hcoord j).aemeasurable
        _ = _ := covariance_eval_multivariateGaussian hK i j
    rw [covariance_add_left (hx i) (hy i) ((hx j).add (hy j)),
      covariance_add_right (hx i) (hx j) (hy j),
      covariance_add_right (hy i) (hx j) (hy j),
      hxy, covariance_comm (y i) (x j), hxy, add_zero, zero_add, hxx, hyy]

/-- Pad to covariance reference `a² R` while reserving Gaussian covariance
`(1 - a²) R` for the final convolution. -/
theorem split_noise (ν : Measure (Space n)) [IsProbabilityMeasure ν] (J R : Sq n)
    {a B : ℝ} (ha : 0 < a) (ha' : a < 1) (hm : MemLp id 2 ν) (hc : ∫ z, z ∂ν = 0)
    (hJ : J.PosSemidef) (hJ' : J ≤ a ^ 2 • R) (hR : R.PosDef)
    (hf : klDiv ν (multivariateGaussian 0 J) ≠ ∞)
    (hkl : 2 * (klDiv ν (multivariateGaussian 0 J)).toReal ≤ B) :
    ∃ μ : Measure (Space n), IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
      (∫ z, z ∂μ = 0) ∧
      (NoiseComparison.covarianceMatrix μ - a ^ 2 • R = NoiseComparison.covarianceMatrix ν - J) ∧
      klDiv μ (multivariateGaussian 0 (a ^ 2 • R)) ≠ ∞ ∧
      2 * (klDiv μ (multivariateGaussian 0 (a ^ 2 • R))).toReal ≤ B ∧
      μ ∗ multivariateGaussian 0 ((1 - a ^ 2) • R) = ν ∗ multivariateGaussian 0 (R - J) := by
  let K := a ^ 2 • R - J
  have hK : K.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hJ')
  have hT : ((1 - a ^ 2) • R).PosSemidef :=
    hR.posSemidef.smul (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha'.le)])
  let G := multivariateGaussian 0 K
  let μ := ν ∗ G
  obtain ⟨hmem, hmean, hcov⟩ := pad_moments ν K hK hm hc
  have hJK : J + K = a ^ 2 • R := by dsimp [K]; abel
  have hle : klDiv μ (multivariateGaussian 0 (a ^ 2 • R)) ≤ klDiv ν (multivariateGaussian 0 J) := by
    rw [← hJK, ← gaussian_conv J K hJ hK]
    refine (klDiv_map_le (ν.prod G) ((multivariateGaussian 0 J).prod G)
      (measurable_fst.add measurable_snd)).trans_eq ?_
    simpa only [Measure.compProd_const] using klDiv_compProd_left ν
      (multivariateGaussian 0 J) (Kernel.const _ G)
  refine ⟨μ, inferInstance, hmem, hmean, ?_, ne_top_of_le_ne_top hf hle,
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf hle) zero_le_two).trans hkl, ?_⟩
  · change NoiseComparison.covarianceMatrix (ν ∗ G) - a ^ 2 • R = _
    rw [hcov]
    dsimp [K]
    abel
  · change (ν ∗ multivariateGaussian 0 K) ∗ multivariateGaussian 0 ((1 - a ^ 2) • R) = _
    rw [Measure.conv_assoc, gaussian_conv K _ hK hT]
    congr 2
    dsimp [K]
    rw [sub_add_eq_add_sub, ← add_smul, add_sub_cancel, one_smul]

end Capacity.Replacement
