import Six.VectorTransport
import Networks.HeatDensityEntropy
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Gaussian transportation in the channel coordinates. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel (Space)
open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}

private theorem isUnit_covarianceSqrt (hH : H.PosDef) : IsUnit (CFC.sqrt H) := by
  have hdet : (CFC.sqrt H).det * (CFC.sqrt H).det = H.det := by
    rw [← det_mul, CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  refine isUnit_iff_ne_zero.mpr fun hzero ↦ hH.det_pos.ne' ?_
  rw [← hdet, hzero, zero_mul]

private theorem isUnit_covarianceSqrtCLM (hH : H.PosDef) :
    IsUnit (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H)) :=
  (isUnit_covarianceSqrt hH).map (toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toMonoidHom

/-- The positive square root of the covariance acts as an invertible linear map. -/
def covarianceSqrtEquiv (hH : H.PosDef) : Space n ≃L[ℝ] Space n :=
  ContinuousLinearEquiv.ofUnit (isUnit_covarianceSqrtCLM hH).unit

@[simp] theorem covarianceSqrtEquiv_apply (hH : H.PosDef) (x : Space n) :
    covarianceSqrtEquiv hH x = toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H) x := by
  unfold covarianceSqrtEquiv
  change (↑(isUnit_covarianceSqrtCLM hH).unit : Space n →L[ℝ] Space n) x = _
  simp

/-- The squared operator norm of the positive square root equals the covariance norm. -/
theorem covarianceSqrtEquiv_norm_sq (hH : H.PosDef) :
    ‖(covarianceSqrtEquiv hH : Space n →L[ℝ] Space n)‖ ^ 2 = ‖H‖ := by
  have hE : (covarianceSqrtEquiv hH : Space n →L[ℝ] Space n) =
      toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H) := ContinuousLinearMap.ext (covarianceSqrtEquiv_apply hH)
  have hs : IsSelfAdjoint (CFC.sqrt H) := (CFC.sqrt_nonneg H).isSelfAdjoint
  rw [hE, l2_opNorm_toEuclideanCLM, sq, ← CStarRing.norm_star_mul_self, hs.star_eq,
    CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]

private def gaussianAffineEquiv (m : Space n) (hH : H.PosDef) : Space n ≃ᵐ Space n where
  toFun x := m + covarianceSqrtEquiv hH x
  invFun y := (covarianceSqrtEquiv hH).symm (y - m)
  left_inv := by
    intro x
    dsimp only
    rw [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  right_inv := by
    intro y
    dsimp only
    rw [ContinuousLinearEquiv.apply_symm_apply, add_comm m, sub_add_cancel]
  measurable_toFun := measurable_const.add (covarianceSqrtEquiv hH).continuous.measurable
  measurable_invFun := (covarianceSqrtEquiv hH).symm.continuous.measurable.comp
    (measurable_id.sub_const m)

/-- Whitening gives Gaussian transportation with the exact quadratic cost
in the inverse covariance, also for conditional laws. -/
theorem gaussian_transport_whitened (m : Space n) (hH : H.PosDef) :
    Six.Transport.Bound (multivariateGaussian m H)
      (fun z => ENNReal.ofReal (‖(covarianceSqrtEquiv hH).symm (z.1 - z.2)‖ ^ 2)) := by
  let e := gaussianAffineEquiv m hH
  have he : (stdGaussian (Space n)).map e = multivariateGaussian m H := by
    unfold multivariateGaussian
    rfl
  rw [← he]
  apply Six.Transport.Bound.map (Six.VectorTransport.standard n) e (by fun_prop)
  intro x y
  change ENNReal.ofReal (‖(covarianceSqrtEquiv hH).symm
    ((m + covarianceSqrtEquiv hH x) - (m + covarianceSqrtEquiv hH y))‖ ^ 2) = _
  rw [add_sub_add_left_eq_sub, ← map_sub, ContinuousLinearEquiv.symm_apply_apply]

private theorem covariance_cost_le (hH : H.PosDef) (v : Space n) :
    ‖v‖ ^ 2 ≤ ‖H‖ * ‖(covarianceSqrtEquiv hH).symm v‖ ^ 2 := by
  let L := covarianceSqrtEquiv hH
  have hop := (L : Space n →L[ℝ] Space n).le_opNorm (L.symm v)
  change ‖L (L.symm v)‖ ≤ ‖(L : Space n →L[ℝ] Space n)‖ * ‖L.symm v‖ at hop
  rw [L.apply_symm_apply] at hop
  calc
    _ ≤ (‖(L : Space n →L[ℝ] Space n)‖ * ‖L.symm v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = _ := by rw [mul_pow, covarianceSqrtEquiv_norm_sq hH]

/-- A coupling kernel for Gaussian transportation in squared Euclidean norm. -/
theorem gaussian_transport_kernel {U : Type} [MeasurableSpace U]
    (θ : Kernel U (Space n)) [IsMarkovKernel θ] (m : Space n) (hH : H.PosDef) :
    ∃ κ : Kernel U (Space n × Space n), IsMarkovKernel κ ∧
      (∀ u, (κ u).map Prod.fst = θ u) ∧
      (∀ u, (κ u).map Prod.snd = multivariateGaussian m H) ∧
      ∀ u, (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂κ u) ≤
        ENNReal.ofReal (2 * ‖H‖) * klDiv (θ u) (multivariateGaussian m H) := by
  obtain ⟨κ, hκ, hfst, hsnd, hc⟩ := gaussian_transport_whitened m hH θ
  refine ⟨κ, hκ, hfst, hsnd, fun u ↦ ?_⟩
  calc
    _ ≤ ∫⁻ z : Space n × Space n, ENNReal.ofReal ‖H‖ *
        ENNReal.ofReal (‖(covarianceSqrtEquiv hH).symm (z.1 - z.2)‖ ^ 2) ∂κ u :=
      lintegral_mono fun z ↦ by
        rw [← ENNReal.ofReal_mul (norm_nonneg H)]
        exact ENNReal.ofReal_le_ofReal (covariance_cost_le hH (z.1 - z.2))
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc
        _ ≤ ENNReal.ofReal ‖H‖ * (2 * klDiv (θ u) (multivariateGaussian m H)) := by
          gcongr
          exact hc u
        _ = _ := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal ‖H‖),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- Gaussian transportation in squared Euclidean norm when the divergence is finite. -/
theorem gaussian_transport (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    (m : Space n) (hH : H.PosDef) (hKL : klDiv μ (multivariateGaussian m H) ≠ ∞) :
    ∃ η : Measure (Space n × Space n), IsProbabilityMeasure η ∧
      η.map Prod.fst = μ ∧ η.map Prod.snd = multivariateGaussian m H ∧
      Integrable (fun z => ‖z.1 - z.2‖ ^ 2) η ∧
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂η) ≤ 2 * ‖H‖ * (klDiv μ (multivariateGaussian m H)).toReal := by
  obtain ⟨κ, hκ, hfst, hsnd, hc⟩ := gaussian_transport_kernel (Kernel.const Unit μ) m hH
  have hcost := hc ()
  rw [Kernel.const_apply, ← ENNReal.ofReal_toReal hKL,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖H‖)] at hcost
  have hn : 0 ≤ᵐ[κ ()] (fun z => ‖z.1 - z.2‖ ^ 2) := ae_of_all _ fun _ ↦ sq_nonneg _
  have hi : Integrable (fun z => ‖z.1 - z.2‖ ^ 2) (κ ()) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hn).mpr (hcost.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcost
  exact ⟨κ (), inferInstance, hfst (), hsnd (), hi, hcost⟩

open Capacity.NoiseComparison (densityMeasure)

/-- The probability law of a finite signal smoothed with positive definite Gaussian noise. -/
theorem mixtureDensity_isProbabilityMeasure {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (X : Ω → Space n) (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    IsProbabilityMeasure (densityMeasure (mixtureDensity p X H)) := by
  apply isProbabilityMeasure_iff.mpr
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (mixtureDensity_integrable p X hH)
      (ae_of_all _ fun x ↦ (mixtureDensity_pos X hH hp hp1 x).le),
    mixtureDensity_integral X hH hp hp1, ENNReal.ofReal_one]

/-- A positive, normalized density ratio gives the same divergence in the
pointwise density and measure formulations. -/
theorem klDiv_eq_densityKL {f g : Space n → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfpos : ∀ x, 0 < f x) (hgpos : ∀ x, 0 < g x)
    [IsProbabilityMeasure (densityMeasure f)] [IsProbabilityMeasure (densityMeasure g)]
    (hi : Integrable (fun x ↦ f x * Real.log (f x / g x))) :
    klDiv (densityMeasure f) (densityMeasure g) ≠ ∞ ∧
      (klDiv (densityMeasure f) (densityMeasure g)).toReal = densityKL f g := by
  have hn : ∀ᵐ x ∂(volume : Measure (Space n)), ENNReal.ofReal (g x) ≠ 0 :=
    ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hgpos x)).ne'
  have hfinite (v : Space n → ℝ) : ∀ᵐ x ∂(volume : Measure (Space n)), ENNReal.ofReal (v x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hac : densityMeasure f ≪ volume := withDensity_absolutelyContinuous _ _
  have hfg : densityMeasure f ≪ densityMeasure g :=
    hac.trans (withDensity_absolutelyContinuous' hg.ennreal_ofReal.aemeasurable hn)
  have hllr : llr (densityMeasure f) (densityMeasure g) =ᵐ[densityMeasure f]
      fun x ↦ Real.log (f x / g x) := by
    apply hac.ae_le
    filter_upwards [Measure.rnDeriv_withDensity volume hf.ennreal_ofReal,
      Measure.rnDeriv_withDensity_right (densityMeasure f) volume
        hg.ennreal_ofReal.aemeasurable hn (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)]
      with x hx hy
    change Real.log (((densityMeasure f).rnDeriv
      (volume.withDensity (fun y ↦ ENNReal.ofReal (g y)))) x).toReal = _
    rw [hy]
    unfold densityMeasure
    rw [hx, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hgpos x).le, ENNReal.toReal_ofReal (hfpos x).le]
    congr 1
    rw [div_eq_mul_inv, mul_comm]
  have hlog : Integrable (fun x ↦ Real.log (f x / g x)) (densityMeasure f) := by
    rw [densityMeasure, integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal (hfinite f)]
    simpa only [ENNReal.toReal_ofReal (hfpos _).le, smul_eq_mul] using hi
  refine ⟨klDiv_ne_top hfg (hlog.congr hllr.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hfg (by simp), integral_congr_ae hllr,
    densityMeasure, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal (hfinite f),
    densityKL]
  simp only [ENNReal.toReal_ofReal (hfpos _).le, smul_eq_mul]

/-- Every finite Gaussian mixture has finite relative entropy to a nonsingular Gaussian.
The real value is the relative entropy of the corresponding positive densities. -/
theorem mixture_density_klDiv {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (X : Ω → Space n)
    {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (m : Space n) (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    let μ := densityMeasure (mixtureDensity p X N)
    klDiv μ (multivariateGaussian m H) ≠ ∞ ∧
      (klDiv μ (multivariateGaussian m H)).toReal =
        densityKL (mixtureDensity p X N) (fun y ↦ gaussianDensity H (y - m)) := by
  intro μ
  let f := mixtureDensity p X N
  let g := fun y : Space n ↦ gaussianDensity H (y - m)
  have hG : densityMeasure g = multivariateGaussian m H := gaussianDensity_measure m hH
  let : IsProbabilityMeasure μ := mixtureDensity_isProbabilityMeasure X hN hp hp1
  let : IsProbabilityMeasure (densityMeasure g) := hG.symm ▸ inferInstance
  have hf := (contDiff_mixtureDensity p X N 0).continuous.measurable
  have hg := (contDiff_gaussianDensity H 0).continuous.measurable.comp (measurable_id.sub_const m)
  have hfpos : ∀ x, 0 < f x := mixtureDensity_pos X hN hp hp1
  have hgpos : ∀ x, 0 < g x := fun x ↦ gaussianDensity_pos hH (x - m)
  have hi := integrable_densityKL hfpos hgpos
    (integrable_mixtureDensity_log_mixtureDensity X X hN hN hp hp1 hp hp1)
    (integrable_mixtureDensity_log_gaussianDensity X m hN hH hp hp1)
  exact hG ▸ klDiv_eq_densityKL hf hg hfpos hgpos hi

/-- Gaussian transportation for the actual finite mixture, with the density form of KL. -/
theorem gaussian_mixture_transport {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (X : Ω → Space n)
    {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (m : Space n) (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    ∃ η : Measure (Space n × Space n), IsProbabilityMeasure η ∧
      η.map Prod.fst = densityMeasure (mixtureDensity p X N) ∧
      η.map Prod.snd = multivariateGaussian m H ∧
      Integrable (fun z => ‖z.1 - z.2‖ ^ 2) η ∧
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂η) ≤
        2 * ‖H‖ * densityKL (mixtureDensity p X N) (fun y ↦ gaussianDensity H (y - m)) := by
  let : IsProbabilityMeasure (densityMeasure (mixtureDensity p X N)) :=
    mixtureDensity_isProbabilityMeasure X hN hp hp1
  obtain ⟨hKL, hEq⟩ := mixture_density_klDiv X hN m hH hp hp1
  simpa only [hEq] using gaussian_transport (densityMeasure (mixtureDensity p X N)) m hH hKL

end Networks.Heat
