import Capacity.NoiseComparison
import Capacity.Reduction
import Capacity.CovarianceTransport

/-! Gaussian smoothing and contraction of the divergence to a Gaussian with
matching covariance. The increment of the noise can be singular. -/

noncomputable section

namespace Capacity.OutputDPI

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open Letters.Channel Letters.Smoothed Capacity.NoiseComparison
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open scoped MeasureTheory

variable {n : ℕ}

/-- The output law for independent centered Gaussian noise of covariance R. -/
def withGaussian (x : Letters.Channel.Input n) (R : Sq n) : Measure (Space n) :=
  (x.μ.prod (multivariateGaussian 0 R)).map (fun p => x.X p.1 + p.2)

instance (x : Letters.Channel.Input n) (R : Sq n) : IsProbabilityMeasure (withGaussian x R) :=
  (Measure.isProbabilityMeasure_map_iff
    ((x.measurable_X.comp measurable_fst).add measurable_snd).aemeasurable).mpr inferInstance

private theorem as_conv (x : Letters.Channel.Input n) (R : Sq n) :
    withGaussian x R = x.μ.map x.X ∗ multivariateGaussian 0 R := by
  have he := Measure.map_prod_map x.μ (multivariateGaussian (0 : Space n) R)
    x.measurable_X measurable_id
  rw [Measure.map_id] at he
  rw [Measure.conv, he, Measure.map_map (by fun_prop) (x.measurable_X.prodMap measurable_id)]
  rfl

theorem gaussian_conv {R S : Sq n} (hR : R.PosSemidef) (hS : S.PosSemidef) :
    multivariateGaussian (0 : Space n) R ∗ multivariateGaussian 0 S =
      multivariateGaussian 0 (R + S) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_multivariateGaussian hR, charFun_multivariateGaussian hS,
    charFun_multivariateGaussian (hR.add hS), ← Complex.exp_add, add_mulVec, dotProduct_add]
  simp only [inner_zero_right, Complex.ofReal_zero, Complex.ofReal_add]
  ring_nf

private theorem contract (μ ν ρ : Measure (Space n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    klDiv (μ ∗ ρ) (ν ∗ ρ) ≤ klDiv μ ν := by
  refine (klDiv_map_le (μ.prod ρ) (ν.prod ρ)
    (measurable_fst.add measurable_snd)).trans_eq ?_
  simpa only [Measure.compProd_const] using klDiv_compProd_left μ ν (Kernel.const _ ρ)

private theorem data_processing (x : Letters.Channel.Input n) {R : Sq n} (hR : R.PosSemidef) (hle : R ≤ 1) :
    klDiv (withGaussian x 1) (multivariateGaussian 0 (Channel.secondMoment x + 1)) ≤
      klDiv (withGaussian x R) (multivariateGaussian 0 (Channel.secondMoment x + R)) := by
  have hS : (1 - R).PosSemidef := nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have hc := contract (withGaussian x R) (multivariateGaussian 0 (Channel.secondMoment x + R))
    (multivariateGaussian 0 (1 - R))
  rw [as_conv, Measure.conv_assoc, gaussian_conv hR hS,
    gaussian_conv ((Channel.secondMoment_posSemidef x).add hR) hS,
    add_assoc, show R + (1 - R) = 1 by abel] at hc
  rwa [as_conv, as_conv]

theorem entropy_one (x : Letters.Channel.Input n) :
    differentialEntropy (withGaussian x 1) = entropy x.μ x.X := by
  rw [withGaussian, multivariateGaussian_zero_one, observation_law x.measurable_X,
    show volume.withDensity (fun y => ENNReal.ofReal (density x.μ x.X y)) =
      densityMeasure (density x.μ x.X) from rfl,
    entropy_density (measurable_density x.measurable_X) (density_pos x.measurable_X),
    densityMeasure, integral_withDensity_eq_integral_toReal_smul
      (measurable_density x.measurable_X).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (density_pos x.measurable_X _).le, entropy]

/-- Whiten the noise and pull back the density of the standard smoothed law. -/
theorem output_density (x : Letters.Channel.Input n) {R : Sq n} (hR : R.PosDef) :
    ∃ f : Space n → ℝ, Measurable f ∧ (∀ y, 0 < f y) ∧
      withGaussian x R = densityMeasure f ∧
      Integrable (fun y => -Real.log (f y)) (withGaussian x R) := by
  let A := CFC.sqrt R
  have hd : A.det ^ 2 = R.det := by
    rw [sq, ← det_mul, CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg]
  have hdet : A.toEuclideanLin.det ≠ 0 := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hd
    exact hR.det_pos.ne hd
  let L := A.toEuclideanLin.equivOfDetNeZero hdet
  let w := fun i => L.symm (x.X i)
  have hw : Measurable w := L.symm.toLinearMap.continuous_of_finiteDimensional.measurable.comp
    x.measurable_X
  have hL : Measurable L := L.toLinearMap.continuous_of_finiteDimensional.measurable
  have hw₂ : Integrable (fun i => ‖w i‖ ^ 2) x.μ := by
    have hl := (memLp_two_iff_integrable_sq_norm x.measurable_X.aestronglyMeasurable).mpr x.energy
    exact (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp
      (hl.continuousLinearMap_comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let ν := (x.μ.prod (stdGaussian (Space n))).map (fun p => w p.1 + p.2)
  have ho : Measurable (fun p : x.Ω × Space n => w p.1 + p.2) :=
    (hw.comp measurable_fst).add measurable_snd
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  have hout : withGaussian x R = ν.map L := by
    have hmap := ((MeasurePreserving.id x.μ).prod (Channel.law_gaussianInput R)).map_eq
    unfold ν
    have hm : Measurable (fun p : x.Ω × Space n => x.X p.1 + p.2) :=
      (x.measurable_X.comp measurable_fst).add measurable_snd
    rw [withGaussian, ← hmap, Measure.map_map hm
      (measurable_id.prodMap (Channel.measurable_gaussianInput R)),
      Measure.map_map hL ho]
    congr 1
    funext p
    change x.X p.1 + L p.2 = L (L.symm (x.X p.1) + p.2)
    rw [map_add, L.apply_symm_apply]
  let f₀ := density x.μ w
  have hf := measurable_density (μ := x.μ) hw
  have hp := density_pos (μ := x.μ) hw
  have hν : ν = densityMeasure f₀ := observation_law hw
  have hlog : Integrable (fun y => -Real.log (f₀ y)) ν := by
    rw [hν, densityMeasure, integrable_withDensity_iff_integrable_smul'
      hf.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hp _).le] using integrable_entropy hw hw₂
  let f := fun y => f₀ (L.symm y) / |L.toLinearMap.det|
  have hj := abs_pos.mpr L.isUnit_det'.ne_zero
  have hf' : Measurable f :=
    (hf.comp L.symm.toLinearMap.continuous_of_finiteDimensional.measurable).div_const _
  refine ⟨f, hf', fun y => div_pos (hp _) hj, ?_, ?_⟩
  · rw [hout, hν, densityMeasure_map L _ hf]
  · rw [hout]
    apply (integrable_map_measure (g := fun y => -Real.log (f y))
      hf'.log.neg.aestronglyMeasurable hL.aemeasurable).mpr
    change Integrable (fun y => -Real.log (f (L y))) ν
    have he (y : Space n) : -Real.log (f (L y)) = -Real.log (f₀ y) + Real.log |L.toLinearMap.det| := by
      dsimp only [f]
      rw [L.symm_apply_apply, Real.log_div (hp y).ne' hj.ne']
      ring
    simp_rw [he]
    exact hlog.add (integrable_const _)

theorem output_moments (x : Letters.Channel.Input n) (hx : ∫ i, x.X i ∂x.μ = 0)
    {R : Sq n} (hR : R.PosSemidef) :
    MemLp (id : Space n → Space n) 2 (withGaussian x R) ∧
    (withGaussian x R)[id] = 0 ∧
    covarianceMatrix (withGaussian x R) = Channel.secondMoment x + R := by
  let γ := multivariateGaussian (0 : Space n) R
  let F : x.Ω × Space n → Space n := fun p => x.X p.1 + p.2
  have hγ : MemLp (fun z : Space n => z) 2 γ := IsGaussian.memLp_two_id
  have hX := Channel.input_memLp x
  have hF : MemLp F 2 (x.μ.prod γ) := (hX.comp_fst γ).add (hγ.comp_snd x.μ)
  have hm : Measurable F := (x.measurable_X.comp measurable_fst).add measurable_snd
  have hl : HasLaw F (withGaussian x R) (x.μ.prod γ) := ⟨hm.aemeasurable, rfl⟩
  have hi : MemLp (id : Space n → Space n) 2 (withGaussian x R) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mpr hF
  refine ⟨hi, hl.integral_eq.symm.trans ?_, ?_⟩
  · unfold F
    rw [integral_add ((hX.integrable (by norm_num)).comp_fst γ)
      ((hγ.integrable (by norm_num)).comp_snd x.μ), integral_fun_fst, integral_fun_snd (fun z : Space n => z), hx]
    simp [γ]
  · ext i j
    rw [covarianceMatrix, covarianceBilin_apply_eq_cov hi]
    simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [← hl.covariance_fun_comp (f := fun z => z i) (g := fun z => z j) (by fun_prop) (by fun_prop)]
    change cov[fun p => x.X p.1 i + p.2 i, fun p => x.X p.1 j + p.2 j; x.μ.prod γ] = _
    rw [Channel.covariance_add_prod (Channel.memLp_coordinate hX i) (Channel.memLp_coordinate hX j)
      (Channel.memLp_coordinate hγ i) (Channel.memLp_coordinate hγ j),
      Channel.covariance_eq_input_secondMoment x hx]
    change _ + cov[fun z => z i, fun z => z j; multivariateGaussian 0 R] = _
    rw [covariance_eval_multivariateGaussian hR]
    rfl

/-- The output's divergence from its matching Gaussian is its entropy deficit. -/
theorem matched_divergence (x : Letters.Channel.Input n) (hx : ∫ i, x.X i ∂x.μ = 0)
    {R : Sq n} (hR : R.PosDef) :
    klDiv (withGaussian x R) (multivariateGaussian 0 (Channel.secondMoment x + R)) ≠ ∞ ∧
    2 * (klDiv (withGaussian x R) (multivariateGaussian 0 (Channel.secondMoment x + R))).toReal =
      n + (n : ℝ) * Real.log (2 * Real.pi) + Real.log (Channel.secondMoment x + R).det -
        2 * differentialEntropy (withGaussian x R) := by
  obtain ⟨hl, hc, hcov⟩ := output_moments x hx hR.posSemidef
  have hm := (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp hl
  obtain ⟨f, hf, hp, he, hi⟩ := output_density x hR
  let : IsProbabilityMeasure (densityMeasure f) := he ▸ inferInstance
  have hK : (Channel.secondMoment x + R).PosDef := by
    rw [add_comm]
    exact hR.add_posSemidef (Channel.secondMoment_posSemidef x)
  have hk := kl_reference hf hp (he ▸ hi) (he ▸ hm) hK
  rw [← he, quadratic_moment hm hc, hcov,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hK.det_pos.ne'),
    trace_one, Fintype.card_fin] at hk
  exact hk

/-- Adding the missing independent Gaussian covariance contracts the
divergence to the Gaussian with the same covariance as the output. -/
theorem entropy_bound (x : Letters.Channel.Input n) (hx : ∫ i, x.X i ∂x.μ = 0)
    {R : Sq n} (hR : R.PosDef) (hle : R ≤ 1) :
    2 * differentialEntropy (withGaussian x R) - 2 * entropy x.μ x.X ≤
      Real.log (Channel.secondMoment x + R).det - Real.log (Channel.secondMoment x + 1).det := by
  obtain ⟨hf, hk⟩ := matched_divergence x hx hR
  have hone := (matched_divergence x hx Matrix.PosDef.one).2
  have hd := mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hf (data_processing x hR.posSemidef hle)) (by norm_num : (0 : ℝ) ≤ 2)
  rw [hone, hk, entropy_one] at hd
  linarith only [hd]

end Capacity.OutputDPI
