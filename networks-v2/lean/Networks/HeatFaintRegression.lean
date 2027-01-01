import Networks.HeatDensityNormalize
import Networks.HeatFaintScore
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Regression for the weak observation and the auxiliary observation that
shares its variance-three noise. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The probability of a finite input word given a weak Gaussian observation. -/
def faintPosteriorWeight (p : Ω → ℝ) (B : Ω → Space n) (s : ℝ)
    (x : Space n) (ω : Ω) : ℝ :=
  p ω * gaussianDensity 1 (x - Real.sqrt s • B ω) /
    mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 x

/-- The posterior mean of a function of the finite input. -/
def faintPosteriorMean (p : Ω → ℝ) (B F : Ω → Space n) (s : ℝ)
    (x : Space n) : Space n :=
  ∑ ω, faintPosteriorWeight p B s x ω • F ω

theorem faintPosteriorWeight_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (B : Ω → Space n) (s : ℝ) (x : Space n) (ω : Ω) :
    0 ≤ faintPosteriorWeight p B s x ω := by
  have hG := gaussianDensity_pos (Matrix.PosDef.one (n := Fin n) (R := ℝ))
  refine div_nonneg (mul_nonneg (hp ω) (hG _).le) ?_
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (hG _).le

theorem faintPosteriorWeight_sum {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (B : Ω → Space n) (s : ℝ) (x : Space n) :
    ∑ ω, faintPosteriorWeight p B s x ω = 1 := by
  have hx := mixtureDensity_pos (fun ω => Real.sqrt s • B ω) Matrix.PosDef.one hp hp1 x
  simp only [faintPosteriorWeight, ← Finset.sum_div]
  exact div_self hx.ne'

/-- Conditional component mean of `A + B + G₁ + G₃` given a fixed word and
`x = √s • (B + G₃) + G_(1−3s)`. -/
def faintComponentMean (A B : Ω → Space n) (s : ℝ) (x : Space n) (ω : Ω) : Space n :=
  A ω + B ω + (3 * Real.sqrt s) • (x - Real.sqrt s • B ω)

omit [Fintype Ω] in
theorem faintComponentMean_eq (A B : Ω → Space n) {s : ℝ} (hs : 0 ≤ s)
    (x : Space n) (ω : Ω) :
    faintComponentMean A B s x ω =
      (1 - 3 * s) • B ω + (3 * Real.sqrt s) • x + A ω := by
  unfold faintComponentMean
  rw [smul_sub, smul_smul, mul_assoc, ← pow_two, Real.sq_sqrt hs, sub_smul, one_smul]
  abel

/-- Regress the shared Gaussian noise within each component, then average
against the posterior input weights. -/
theorem faintPosteriorMean_observation {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (A B : Ω → Space n) {s : ℝ} (hs : 0 ≤ s)
    (x : Space n) :
    faintPosteriorMean p B (faintComponentMean A B s x) s x =
      (1 - 3 * s) • faintPosteriorMean p B B s x +
        (3 * Real.sqrt s) • x + faintPosteriorMean p B A s x := by
  simp only [faintPosteriorMean, faintComponentMean_eq A B hs, smul_add,
    Finset.sum_add_distrib, smul_smul, Finset.smul_sum]
  have h₁ : ∑ ω, (faintPosteriorWeight p B s x ω * (1 - 3 * s)) • B ω =
      ∑ ω, ((1 - 3 * s) * faintPosteriorWeight p B s x ω) • B ω := by
    exact Finset.sum_congr rfl fun ω _ => by rw [mul_comm]
  rw [h₁, ← Finset.sum_smul, ← Finset.sum_mul, faintPosteriorWeight_sum hp hp1, one_mul]


section Gaussian

variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
variable {U V : Ξ → Space n}

omit [IsProbabilityMeasure μ] in
theorem gaussian_linear_pair (hU : HasGaussianLaw U μ) (hV : HasGaussianLaw V μ)
    (hind : IndepFun U V μ) (a b c d : ℝ) :
    HasGaussianLaw (fun ω => (a • U ω + b • V ω, c • U ω + d • V ω)) μ := by
  let M := ContinuousLinearMap.fst ℝ (Space n) (Space n)
  let N := ContinuousLinearMap.snd ℝ (Space n) (Space n)
  exact (hind.hasGaussianLaw hU hV).map_fun ((a • M + b • N).prod (c • M + d • N))

theorem covariance_linear_pair (hU : HasGaussianLaw U μ) (hV : HasGaussianLaw V μ)
    (hind : IndepFun U V μ) (a b c d : ℝ) (i j : Fin n) :
    cov[(fun ω => (a • U ω + b • V ω) i), (fun ω => (c • U ω + d • V ω) j); μ] =
      a * c * cov[(fun ω => U ω i), (fun ω => U ω j); μ] +
        b * d * cov[(fun ω => V ω i), (fun ω => V ω j); μ] := by
  let U₁ := fun ω => U ω i
  let U₂ := fun ω => U ω j
  let V₁ := fun ω => V ω i
  let V₂ := fun ω => V ω j
  have hU₁ : MemLp U₁ 2 μ := (hU.map_fun (EuclideanSpace.proj i)).memLp_two
  have hU₂ : MemLp U₂ 2 μ := (hU.map_fun (EuclideanSpace.proj j)).memLp_two
  have hV₁ : MemLp V₁ 2 μ := (hV.map_fun (EuclideanSpace.proj i)).memLp_two
  have hV₂ : MemLp V₂ 2 μ := (hV.map_fun (EuclideanSpace.proj j)).memLp_two
  have h₁ : cov[U₁, V₂; μ] = 0 :=
    (hind.comp (φ := fun x : Space n => x i) (ψ := fun x : Space n => x j)
      (by fun_prop) (by fun_prop)).covariance_eq_zero hU₁ hV₂
  have h₂ : cov[V₁, U₂; μ] = 0 :=
    (hind.symm.comp (φ := fun x : Space n => x i) (ψ := fun x : Space n => x j)
      (by fun_prop) (by fun_prop)).covariance_eq_zero hV₁ hU₂
  change cov[a • U₁ + b • V₁, c • U₂ + d • V₂; μ] = _
  rw [covariance_add_left (hU₁.const_smul a) (hV₁.const_smul b)
    ((hU₂.const_smul c).add (hV₂.const_smul d)),
    covariance_add_right (hU₁.const_smul a) (hU₂.const_smul c) (hV₂.const_smul d),
    covariance_add_right (hV₁.const_smul b) (hU₂.const_smul c) (hV₂.const_smul d)]
  simp only [covariance_smul_left, covariance_smul_right, h₁, h₂, mul_zero, add_zero, zero_add]
  ring

omit [IsProbabilityMeasure μ] in
theorem covariance_eval_hasLaw_gaussian {X : Ξ → Space n} {m : Space n}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m H) μ) (i j : Fin n) :
    cov[(fun ω => X ω i), (fun ω => X ω j); μ] = H i j := by
  rw [hX.covariance_fun_comp (f := fun x : Space n => x i) (g := fun x : Space n => x j)
    (by fun_prop) (by fun_prop)]
  exact covariance_eval_multivariateGaussian hH i j

/-- The shared-noise residual is independent of the unit-variance noise in
`X`. This is the regression coefficient calculation for the actual pair
of independent Gaussian noises in the weak observation. -/
theorem faintNoise_residual_independent {s : ℝ} (hs3 : 3 * s ≤ 1)
    (hU : HasLaw U (multivariateGaussian 0 ((3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    (hV : HasLaw V (multivariateGaussian 0 ((1 - 3 * s) • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    (hind : IndepFun U V μ) :
    IndepFun (fun ω => Real.sqrt s • U ω + V ω)
      (fun ω => (1 - 3 * s) • U ω - (3 * Real.sqrt s) • V ω) μ := by
  let H := fun ω => Real.sqrt s • U ω + V ω
  let R := fun ω => (1 - 3 * s) • U ω + (-(3 * Real.sqrt s)) • V ω
  have h₁ := hU.hasGaussianLaw
  have h₂ := hV.hasGaussianLaw
  have hHR : HasGaussianLaw (fun ω => (H ω, R ω)) μ := by
    simpa only [H, R, one_smul] using gaussian_linear_pair h₁ h₂ hind
      (Real.sqrt s) 1 (1 - 3 * s) (-(3 * Real.sqrt s))
  have huv := hHR.map_equiv_fun ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)))
  have hcov (i j : Fin n) : cov[(fun ω => H ω i), (fun ω => R ω j); μ] = 0 := by
    have hcovU := covariance_eval_hasLaw_gaussian (Matrix.PosSemidef.one.smul (by norm_num)) hU i j
    have hcovV := covariance_eval_hasLaw_gaussian (Matrix.PosSemidef.one.smul (by linarith)) hV i j
    simpa only [H, R, one_smul] using
      (calc
        _ = Real.sqrt s * (1 - 3 * s) * cov[(fun ω => U ω i), (fun ω => U ω j); μ] +
            1 * (-(3 * Real.sqrt s)) * cov[(fun ω => V ω i), (fun ω => V ω j); μ] :=
          covariance_linear_pair h₁ h₂ hind (Real.sqrt s) 1 (1 - 3 * s)
            (-(3 * Real.sqrt s)) i j
        _ = 0 := by
          rw [hcovU, hcovV]
          simp only [Matrix.smul_apply, smul_eq_mul]
          ring)
  have hi := huv.indepFun_of_covariance_eval hcov
  have hj : IndepFun H R μ := hi.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous.measurable
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous.measurable
  simpa only [H, R, neg_smul, ← sub_eq_add_neg] using hj


/-- The mean and the coordinate covariances determine a Euclidean Gaussian. -/
theorem hasLaw_multivariateGaussian_of_moments {X : Ξ → Space n} {m : Space n}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) (hX : HasGaussianLaw X μ)
    (hm : ∫ ω, X ω ∂μ = m)
    (hc : ∀ i j, cov[(fun ω => X ω i), (fun ω => X ω j); μ] = H i j) :
    HasLaw X (multivariateGaussian m H) μ := by
  refine ⟨hX.aemeasurable, ?_⟩
  let _ := hX.isGaussian_map
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian', integral_map hX.aemeasurable aestronglyMeasurable_id]
    exact hm
  · let b := EuclideanSpace.basisFun (Fin n) ℝ
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro j
    change covarianceBilin (μ.map X) (b i) (b j) =
      covarianceBilin (multivariateGaussian m H) (b i) (b j)
    have hmap := covarianceBilin_apply_basisFun
      (fun i => (hX.map_fun (EuclideanSpace.proj i)).memLp_two) i j
    change covarianceBilin (μ.map X) (b i) (b j) = _ at hmap
    rw [hmap]
    change cov[(fun ω => X ω i), (fun ω => X ω j); μ] = _
    rw [hc i j]
    have hg := covarianceBilin_apply_basisFun (μ := multivariateGaussian m H)
      (fun i => (IsGaussian.hasGaussianLaw_id.map_fun (EuclideanSpace.proj i)).memLp_two) i j
    change covarianceBilin ((multivariateGaussian m H).map id) (b i) (b j) = _ at hg
    rw [Measure.map_id] at hg
    rw [hg]
    exact (covariance_eval_multivariateGaussian hH i j).symm

/-- The law of a linear combination of independent Euclidean Gaussians. -/
theorem hasLaw_linear_multivariateGaussian {mU mV : Space n}
    {HU HV : Matrix (Fin n) (Fin n) ℝ} (hHU : HU.PosSemidef) (hHV : HV.PosSemidef)
    (hU : HasLaw U (multivariateGaussian mU HU) μ)
    (hV : HasLaw V (multivariateGaussian mV HV) μ) (hind : IndepFun U V μ)
    (a b : ℝ) : HasLaw (fun ω => a • U ω + b • V ω)
      (multivariateGaussian (a • mU + b • mV) ((a ^ 2) • HU + (b ^ 2) • HV)) μ := by
  have h₁ := hU.hasGaussianLaw
  have h₂ := hV.hasGaussianLaw
  apply hasLaw_multivariateGaussian_of_moments
    ((hHU.smul (sq_nonneg a)).add (hHV.smul (sq_nonneg b)))
    (gaussian_linear_pair h₁ h₂ hind a b a b).fst
  · change (∫ ω, (a • U) ω + (b • V) ω ∂μ) = _
    rw [integral_add (h₁.integrable.smul a) (h₂.integrable.smul b)]
    change (∫ ω, a • U ω ∂μ) + (∫ ω, b • V ω ∂μ) = _
    rw [integral_smul a U, integral_smul b V, hU.integral_eq, hV.integral_eq, integral_id_multivariateGaussian,
      integral_id_multivariateGaussian]
  · intro i j
    rw [covariance_linear_pair h₁ h₂ hind,
      covariance_eval_hasLaw_gaussian hHU hU, covariance_eval_hasLaw_gaussian hHV hV]
    simp [pow_two, Matrix.add_apply, Matrix.smul_apply]

/-- Marginal unit noise in the weak observation and the independent
shared-noise residual of variance `3 * (1 - 3*s)`. -/
theorem faintNoise_marginal_laws {s : ℝ} (hs : 0 ≤ s) (hs3 : 3 * s ≤ 1)
    (hU : HasLaw U (multivariateGaussian 0 ((3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    (hV : HasLaw V (multivariateGaussian 0 ((1 - 3 * s) • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    (hind : IndepFun U V μ) :
    HasLaw (fun ω => Real.sqrt s • U ω + V ω) (multivariateGaussian 0 1) μ ∧
      HasLaw (fun ω => (1 - 3 * s) • U ω - (3 * Real.sqrt s) • V ω)
        (multivariateGaussian 0 ((3 * (1 - 3 * s)) • (1 : Matrix (Fin n) (Fin n) ℝ))) μ := by
  have h₁ := Matrix.PosSemidef.one (n := Fin n) (R := ℝ) |>.smul (show 0 ≤ (3 : ℝ) by norm_num)
  have h₂ := Matrix.PosSemidef.one (n := Fin n) (R := ℝ) |>.smul
    (show 0 ≤ 1 - 3 * s by linarith)
  constructor
  · have h := hasLaw_linear_multivariateGaussian h₁ h₂ hU hV hind (Real.sqrt s) 1
    have he : (Real.sqrt s) ^ 2 • ((3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (1 : ℝ) ^ 2 • ((1 - 3 * s) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
      rw [Real.sq_sqrt hs, one_pow, one_smul, smul_smul, ← add_smul]
      rw [show s * 3 + (1 - 3 * s) = 1 by ring, one_smul]
    simpa only [one_smul, smul_zero, zero_add, he] using h
  · have h := hasLaw_linear_multivariateGaussian h₁ h₂ hU hV hind (1 - 3 * s) (-(3 * Real.sqrt s))
    have he : (1 - 3 * s) ^ 2 • ((3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (-(3 * Real.sqrt s)) ^ 2 • ((1 - 3 * s) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
          (3 * (1 - 3 * s)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simp only [neg_sq, mul_pow, Real.sq_sqrt hs, smul_smul, ← add_smul]
      congr 1
      ring
    simpa only [neg_smul, smul_zero, zero_add, ← sub_eq_add_neg, he] using h

end Gaussian

/-- The generic Gaussian-mixture posterior in the coordinates of the weak observation. -/
theorem faintPosteriorMean_eq_mixturePosteriorMean (p : Ω → ℝ) (B F : Ω → Space n)
    (s : ℝ) (x : Space n) :
    faintPosteriorMean p B F s x = mixturePosteriorMean p (fun ω => Real.sqrt s • B ω) 1 F x := by
  simp only [faintPosteriorMean, faintPosteriorWeight, mixturePosteriorMean,
    Finset.smul_sum, smul_smul, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro ω hω
  rw [mul_comm]


/-- The conditional density of the auxiliary observation given `X = x`.
The variance is that of the shared-noise residual plus the fresh unit noise. -/
def faintObservationConditionalDensity (p : Ω → ℝ) (A B : Ω → Space n)
    (s : ℝ) (x : Space n) : Space n → ℝ :=
  mixtureDensity (faintPosteriorWeight p B s x) (faintComponentMean A B s x)
    ((1 + 3 * (1 - 3 * s)) • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Integration of the conditional density gives the conditional mean used
in the weak observation estimate. -/
theorem faintObservationConditionalDensity_mean {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (A B : Ω → Space n) {s : ℝ} (hs : 0 ≤ s)
    (hs3 : 3 * s ≤ 1) (x : Space n) :
    (∫ y : Space n, y ∂volume.withDensity
      (fun y => ENNReal.ofReal (faintObservationConditionalDensity p A B s x y))) =
      (1 - 3 * s) • faintPosteriorMean p B B s x +
        (3 * Real.sqrt s) • x + faintPosteriorMean p B A s x := by
  have hH := Matrix.PosDef.one (n := Fin n) (R := ℝ) |>.smul
    (show 0 < 1 + 3 * (1 - 3 * s) by linarith)
  unfold faintObservationConditionalDensity
  rw [mixtureDensity_measure _ hH (faintPosteriorWeight_nonneg hp B s x),
    integral_finsetSum_measure (f := fun y : Space n => y) (fun ω _ => Integrable.smul_measure
      (IsGaussian.integrable_id (μ := multivariateGaussian (faintComponentMean A B s x ω)
        ((1 + 3 * (1 - 3 * s)) • (1 : Matrix (Fin n) (Fin n) ℝ)))) ENNReal.ofReal_ne_top),
    ← faintPosteriorMean_observation hp hp1 A B hs x]
  simp only [faintPosteriorMean, integral_smul_measure,
    ENNReal.toReal_ofReal (faintPosteriorWeight_nonneg hp B s x _), integral_id_multivariateGaussian]


open Capacity.NoiseComparison (densityMeasure)

/-- The transition to the auxiliary observation given the weak observation. -/
def faintAuxKernel (p : Ω → ℝ) (A B : Ω → Space n) (s : ℝ) :
    Kernel (Space n) (Space n) :=
  (Kernel.const (Space n) (volume : Measure (Space n))).withDensity
    fun x y => ENNReal.ofReal (faintObservationConditionalDensity p A B s x y)

private theorem faintConditional_measurable (p : Ω → ℝ) (A B : Ω → Space n) (s : ℝ) :
    Measurable (Function.uncurry (faintObservationConditionalDensity p A B s)) := by
  have hD (H : Matrix (Fin n) (Fin n) ℝ) : Measurable (gaussianDensity H) :=
    (contDiff_gaussianDensity H 0).continuous.measurable
  have hM : Measurable (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1) :=
    (contDiff_mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 0).continuous.measurable
  unfold faintObservationConditionalDensity Function.uncurry mixtureDensity faintPosteriorWeight
  have hM' := hM.comp (measurable_fst : Measurable (Prod.fst : Space n × Space n → Space n))
  unfold mixtureDensity at hM'
  unfold faintComponentMean
  fun_prop

theorem faintAuxKernel_apply (p : Ω → ℝ) (A B : Ω → Space n) (s : ℝ) (x : Space n) :
    faintAuxKernel p A B s x = densityMeasure (faintObservationConditionalDensity p A B s x) := by
  unfold faintAuxKernel
  rw [Kernel.withDensity_apply _ (faintConditional_measurable p A B s).ennreal_ofReal]
  rfl

theorem isMarkovKernel_faintAuxKernel {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (A B : Ω → Space n) {s : ℝ} (hs3 : 3 * s ≤ 1) :
    IsMarkovKernel (faintAuxKernel p A B s) := by
  refine ⟨fun x => ⟨?_⟩⟩
  have hH := Matrix.PosDef.one (n := Fin n) (R := ℝ) |>.smul
    (show 0 < 1 + 3 * (1 - 3 * s) by linarith)
  rw [faintAuxKernel_apply, densityMeasure, faintObservationConditionalDensity,
    mixtureDensity_measure _ hH (faintPosteriorWeight_nonneg hp B s x),
    ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [ smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => faintPosteriorWeight_nonneg hp B s x ω),
    faintPosteriorWeight_sum hp hp1, ENNReal.ofReal_one]

/-- The joint density, formed by summing the products of the marginal and
conditional Gaussian density in each input component. -/
def faintJointDensity (p : Ω → ℝ) (A B : Ω → Space n) (s : ℝ)
    (z : Space n × Space n) : ℝ :=
  ∑ ω, (p ω * gaussianDensity 1 (z.1 - Real.sqrt s • B ω)) *
    gaussianDensity ((1 + 3 * (1 - 3 * s)) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (z.2 - faintComponentMean A B s z.1 ω)

theorem faintJointDensity_factor {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (A B : Ω → Space n) (s : ℝ) (z : Space n × Space n) :
    faintJointDensity p A B s z =
      mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 z.1 *
        faintObservationConditionalDensity p A B s z.1 z.2 := by
  have hM := mixtureDensity_pos (fun ω => Real.sqrt s • B ω) Matrix.PosDef.one hp hp1 z.1
  unfold faintJointDensity faintObservationConditionalDensity
  conv_rhs => rhs; unfold mixtureDensity
  simp only [faintPosteriorWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  field_simp

theorem faintJointDensity_measure_eq_compProd {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (A B : Ω → Space n) {s : ℝ} (hs3 : 3 * s ≤ 1) :
    volume.withDensity (fun z => ENNReal.ofReal (faintJointDensity p A B s z)) =
      (densityMeasure (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1)) ⊗ₘ
        faintAuxKernel p A B s := by
  have : IsMarkovKernel ((Kernel.const (Space n) (volume : Measure (Space n))).withDensity
      fun x y => ENNReal.ofReal (faintObservationConditionalDensity p A B s x y)) :=
    isMarkovKernel_faintAuxKernel hp hp1 A B hs3
  have hm : Measurable (fun x => ENNReal.ofReal (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 x)) :=
    (contDiff_mixtureDensity p (fun ω => Real.sqrt s • B ω) 1 0).continuous.measurable.ennreal_ofReal
  unfold densityMeasure faintAuxKernel
  rw [Measure.withDensity_compProd_withDensity hm (faintConditional_measurable p A B s).ennreal_ofReal,
    Measure.compProd_const, ← Measure.volume_eq_prod]
  congr 1
  funext z
  rw [faintJointDensity_factor hp hp1, ENNReal.ofReal_mul
    (mixtureDensity_pos (fun ω => Real.sqrt s • B ω) Matrix.PosDef.one hp hp1 z.1).le]

end Networks.Heat
