import Networks.HeatNoise
import Networks.HeatCrossExperiment
import Networks.HeatDensityMoments
import Networks.CutCovarianceMoments
import Networks.RangeHeatFisher
import Networks.RangeHeatScoreStein
import Networks.HeatClipLogDet

/-! The mean linear score in the Gaussian replacement. The reference
covariance cancels the shared white-noise covariance of the two marginals. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Letters.Channel Matrix Heat HeatFlow Lupin CoreScore
open LupinDiscrete
open scoped ENNReal InnerProductSpace MatrixOrder

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem integral_quadratic_eq_trace {U : Ω → Space n} (hU : MemLp U 2 μ)
    (J : CovMatrix n) :
    (∫ ω, ⟪U ω, J.toEuclideanLin (U ω)⟫_ℝ ∂μ) =
      (J * CutCovariance.secondMoment μ U).trace := by
  have int (i j : Fin n) : Integrable (fun ω => U ω i * U ω j) μ :=
    (Capacity.Channel.memLp_coordinate hU i).integrable_mul
      (Capacity.Channel.memLp_coordinate hU j)
  have he (ω : Ω) : ⟪U ω, J.toEuclideanLin (U ω)⟫_ℝ =
      ∑ i, ∑ j, J i j * (U ω j * U ω i) := by
    rw [real_inner_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply, mulVec,
      dotProduct, Finset.mul_sum]
    congr 1
    funext i
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  trans ∑ i, ∫ ω, ∑ j, J i j * (U ω j * U ω i) ∂μ
  · exact integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (int j i).const_mul (J i j)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, CutCovariance.secondMoment,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (int j i).const_mul (J i j))]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

private theorem integrable_pairing {U G : Ω → Space n} (hU : MemLp U 2 μ) (hG : MemLp G 2 μ)
    (J : CovMatrix n) : Integrable (fun ω => ⟪U ω, J.toEuclideanLin (G ω)⟫_ℝ) μ := by
  have hJG := hG.continuousLinearMap_comp J.toEuclideanLin.toContinuousLinearMap
  exact (hU.norm.integrable_mul hJG.norm).mono'
    (hU.aestronglyMeasurable.inner hJG.aestronglyMeasurable)
    (ae_of_all _ fun _ => abs_real_inner_le_norm _ _)

/-- The coupling enters only through the nonnegative displacement term
when the deterministic coefficient is positive semidefinite. -/
theorem integral_linear_eq_secondMoment {U G : Ω → Space n} (hU : MemLp U 2 μ)
    (hG : MemLp G 2 μ) {J : CovMatrix n} (hJ : J.IsHermitian) :
    2 * (∫ ω, ⟪U ω - G ω, J.toEuclideanLin (G ω)⟫_ℝ ∂μ) =
      (J * (CutCovariance.secondMoment μ U - CutCovariance.secondMoment μ G)).trace -
        ∫ ω, ⟪U ω - G ω, J.toEuclideanLin (U ω - G ω)⟫_ℝ ∂μ := by
  have hsym := isSymmetric_toEuclideanLin_iff.mpr hJ
  have he (ω : Ω) : ⟪U ω, J.toEuclideanLin (U ω)⟫_ℝ =
      ⟪G ω, J.toEuclideanLin (G ω)⟫_ℝ + 2 * ⟪U ω - G ω, J.toEuclideanLin (G ω)⟫_ℝ +
        ⟪U ω - G ω, J.toEuclideanLin (U ω - G ω)⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    have hcross : ⟪G ω, J.toEuclideanLin (U ω)⟫_ℝ =
        ⟪U ω, J.toEuclideanLin (G ω)⟫_ℝ :=
      (hsym (G ω) (U ω)).symm.trans (real_inner_comm _ _)
    rw [hcross]
    ring
  have hdd := hU.sub hG
  have hgg := integrable_pairing hG hG J
  have hdg := integrable_pairing hdd hG J
  have hdd' := integrable_pairing hdd hdd J
  have hs₁ := integral_add (hgg.add (hdg.const_mul 2)) hdd'
  have hs₂ := integral_add hgg (hdg.const_mul 2)
  simp only [Pi.add_apply, Pi.sub_apply] at hs₁ hs₂
  have h := integral_congr_ae (ae_of_all μ he)
  rw [hs₁, hs₂, integral_const_mul, integral_quadratic_eq_trace hU,
    integral_quadratic_eq_trace hG] at h
  rw [mul_sub, trace_sub]
  linarith only [h]

private theorem mixture_marginal_moments {S : Type*} [Fintype S] {p : S → ℝ}
    (X : S → Space n) {H : CovMatrix n} (hH : H.PosDef)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) (hX : mean p X = 0)
    {U : Ω → Space n} (hU : Measurable U)
    (hu : μ.map U = volume.withDensity (fun y => ENNReal.ofReal (mixtureDensity p X H y))) :
    MemLp U 2 μ ∧ CutCovariance.secondMoment μ U = covariance p X + H := by
  have hmeas : Measurable (fun y => ENNReal.ofReal (mixtureDensity p X H y)) :=
    (contDiff_mixtureDensity p X H 0).continuous.measurable.ennreal_ofReal
  have hfin : ∀ᵐ y ∂volume, ENNReal.ofReal (mixtureDensity p X H y) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hnon (y : Space n) : 0 ≤ mixtureDensity p X H y :=
    (mixtureDensity_pos X hH hp hp1 y).le
  have hmap : MemLp (id : Space n → Space n) 2 (μ.map U) := by
    rw [hu, memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable,
      integrable_withDensity_iff_integrable_smul' hmeas hfin]
    simpa only [id_eq, ENNReal.toReal_ofReal (hnon _), smul_eq_mul] using
      mixtureDensity_integrable_norm_pow p X hH 2
  refine ⟨hmap.comp_of_map hU.aemeasurable, ?_⟩
  ext i j
  have hm : Measurable (fun y : Space n => y i * y j) :=
    (EuclideanSpace.proj i).continuous.measurable.mul (EuclideanSpace.proj j).continuous.measurable
  simp only [CutCovariance.secondMoment, Matrix.of_apply, Matrix.add_apply]
  rw [← integral_map hU.aemeasurable hm.aestronglyMeasurable, hu,
    integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  simpa only [ENNReal.toReal_ofReal (hnon _), smul_eq_mul] using
    mixtureDensity_second_moment X hH hp1 hX i j

private theorem gaussian_marginal_moments {H : CovMatrix n} (hH : H.PosSemidef)
    {G : Ω → Space n} (hG : Measurable G)
    (hglaw : μ.map G = multivariateGaussian (0 : Space n) H) :
    MemLp G 2 μ ∧ CutCovariance.secondMoment μ G = H := by
  have hm : MemLp (id : Space n → Space n) 2
      (multivariateGaussian (0 : Space n) H) := IsGaussian.memLp_two_id
  refine ⟨(hglaw ▸ hm).comp_of_map hG.aemeasurable, ?_⟩
  ext i j
  let L (k : Fin n) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k
  have lmeas (k : Fin n) : Measurable (fun y : Space n => y k) := (L k).continuous.measurable
  have hm0 (k : Fin n) : (∫ y : Space n, y k ∂multivariateGaussian 0 H) = 0 := by
    rw [← EuclideanSpace.coe_proj, IsGaussian.integral_dual, integral_id_multivariateGaussian]
    exact (L k).map_zero
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : Space n)) hH i j
  have hcoord (k : Fin n) : MemLp (fun y : Space n => y k) 2 (multivariateGaussian 0 H) :=
    hm.continuousLinearMap_comp (L k)
  rw [ProbabilityTheory.covariance_eq_sub (hcoord i) (hcoord j), hm0 i, hm0 j,
    zero_mul, sub_zero] at hcov
  simp only [CutCovariance.secondMoment, Matrix.of_apply]
  have hmeas : Measurable (fun y : Space n => y i * y j) := (lmeas i).mul (lmeas j)
  rw [← integral_map hG.aemeasurable hmeas.aestronglyMeasurable, hglaw]
  exact hcov

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {ε T : ℝ} {l : Links}

/-- The reference Fisher matrix is positive and bounded by twice the identity
throughout the replacement interval. -/
theorem replacement_fisher_bounds (X : Experiment V n Δ ε l T) (i : V)
    {u : ℝ} (hu : 0 ≤ u) :
    let H := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
    let J := fisher X.q (X.A i) H
    J.PosSemidef ∧ ((2 : ℝ) • 1 - J).PosSemidef := by
  let H := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
  have hZ : (X.Z i).PosSemidef := spectralCap_posSemidef (by norm_num) (X.hH i)
  have hsc : (1 / 2 : ℝ) ≤ physicalR l + u := by linarith only [X.reg.r_lo, hu]
  have hI : (1 : CovMatrix n).PosDef := PosDef.one
  have hlow : (1 / 2 : ℝ) • (1 : CovMatrix n) ≤ H :=
    (smul_le_smul_of_nonneg_right hsc hI.posSemidef.nonneg).trans
      (le_add_of_nonneg_right (hZ.smul X.reg.links.t_pos.le).nonneg)
  have hpd : H.PosDef := (hI.smul (by linarith only [hsc])).add_posSemidef
    (hZ.smul X.reg.links.t_pos.le)
  have hInv := HeatClip.inv_antitone (hI.smul (by norm_num : (0 : ℝ) < 1 / 2)) hlow
  rw [HeatClip.inv_smul_pos hI (by norm_num : (0 : ℝ) < 1 / 2),
    show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, inv_one] at hInv
  exact ⟨fisher_posSemidef (X.A i) hpd X.hq.1 X.hq.2,
    Matrix.le_iff.mp ((fisher_le_inverse (X.A i) hpd X.hq.1 X.hq.2).trans hInv)⟩

/-- Averaging the derivative over the local A alphabet gives the Fisher
matrix of the reference mixture. -/
theorem replacement_meanScoreDerivative_eq_fisher (X : Experiment V n Δ ε l T) (i : V)
    {u : ℝ} (hu : 0 ≤ u) :
    let H := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
    let obs := fun ω : X.Atom => ω (i, false)
    (∑ a, Posterior.marginal obs X.q a •
      meanScoreDerivative X.q (X.A i) H (X.emit (i, false) a)) =
      fisher X.q (X.A i) H := by
  let H := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
  have hsc : 0 < physicalR l + u := add_pos_of_pos_of_nonneg (physicalR_pos l) hu
  have hZ : (X.Z i).PosSemidef := spectralCap_posSemidef (by norm_num) (X.hH i)
  have hpd : H.PosDef := (PosDef.one.smul hsc).add_posSemidef (hZ.smul X.reg.links.t_pos.le)
  dsimp only
  rw [← average_meanScoreDerivative (X.A i) hpd X.hq.1 X.hq.2]
  ext j k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact HeatPosterior.marginal_sum_mul X.q (fun ω : X.Atom => ω (i, false))
    (fun a => meanScoreDerivative X.q (X.A i) H (X.emit (i, false) a) j k)

/-- In the replacement coupling, the covariance difference is exactly
the excess of the actual interference over its spectral cap, times t. -/
theorem replacement_mean_linear_eq (X : Experiment V n Δ ε l T) (i : V)
    {a : ℝ} (ha : 0 < a) (μ : Measure Ω) {U G : Ω → Space n}
    (hU : Measurable U) (hG : Measurable G)
    (hlawU : μ.map U = volume.withDensity (fun y => ENNReal.ofReal
      (mixtureDensity X.q (fun ω => Real.sqrt (physicalT l) • X.L i ω) (a • 1) y)))
    (hlawG : μ.map G = multivariateGaussian 0 (a • 1 + physicalT l • X.Z i))
    {J : CovMatrix n} (hJ : J.IsHermitian) :
    2 * (∫ ω, ⟪U ω - G ω, J.toEuclideanLin (G ω)⟫_ℝ ∂μ) =
      physicalT l * (J * (X.H i - X.Z i)).trace -
        ∫ ω, ⟪U ω - G ω, J.toEuclideanLin (U ω - G ω)⟫_ℝ ∂μ := by
  let t := physicalT l
  let L := fun ω => Real.sqrt t • X.L i ω
  have hZ : (X.Z i).PosSemidef := spectralCap_posSemidef (by norm_num) (X.hH i)
  have hL : mean X.q L = 0 := by
    rw [show L = _ from rfl, mean_smul, Split.L_centered X i, smul_zero]
  have hcovL : covariance X.q L = t • X.H i := by
    unfold L
    rw [covariance_smul, Real.sq_sqrt X.reg.links.t_pos.le]
    rfl
  obtain ⟨hUm, hU₂⟩ := mixture_marginal_moments L (Matrix.PosDef.one.smul ha) X.hq.1 X.hq.2
    hL hU hlawU
  obtain ⟨hGm, hG₂⟩ := gaussian_marginal_moments
    ((Matrix.PosDef.one.smul ha).posSemidef.add (hZ.smul X.reg.links.t_pos.le)) hG hlawG
  rw [integral_linear_eq_secondMoment hUm hGm hJ, hU₂, hG₂, hcovL]
  rw [show t • X.H i + a • (1 : CovMatrix n) - (a • 1 + t • X.Z i) =
      t • (X.H i - X.Z i) by rw [smul_sub]; abel,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The nonnegative quadratic displacement can be dropped, and the clipped
covariance trace is bounded by the neighborhood budget. -/
theorem replacement_mean_linear_le (X : Experiment V n Δ ε l T) (i : V)
    {a : ℝ} (ha : 0 < a) (μ : Measure Ω) {U G : Ω → Space n}
    (hU : Measurable U) (hG : Measurable G)
    (hlawU : μ.map U = volume.withDensity (fun y => ENNReal.ofReal
      (mixtureDensity X.q (fun ω => Real.sqrt (physicalT l) • X.L i ω) (a • 1) y)))
    (hlawG : μ.map G = multivariateGaussian 0 (a • 1 + physicalT l • X.Z i))
    {J : CovMatrix n} (hJ : J.PosSemidef) (hJtwo : ((2 : ℝ) • 1 - J).PosSemidef) :
    (∫ ω, ⟪U ω - G ω, J.toEuclideanLin (G ω)⟫_ℝ ∂μ) ≤
      2 * physicalT l * X.B₀ i := by
  have hcov : (X.H i - X.Z i).PosSemidef := spectralCap_le _ (X.hH i)
  have htr := Lupin.trace_product_nonneg hJtwo hcov
  rw [Matrix.sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr
  have htrace : (J * (X.H i - X.Z i)).trace ≤ 4 * X.B₀ i := by
    have hc := X.cross_tail i
    linarith only [htr, hc]
  have hnon : 0 ≤ ∫ ω, ⟪U ω - G ω, J.toEuclideanLin (U ω - G ω)⟫_ℝ ∂μ :=
    integral_nonneg fun ω => (Matrix.isPositive_toEuclideanLin_iff.mpr hJ).inner_nonneg_right _
  have hid := replacement_mean_linear_eq X i ha μ hU hG hlawU hlawG hJ.isHermitian
  linarith only [hid, hnon, mul_le_mul_of_nonneg_left htrace X.reg.links.t_pos.le]

/-- The mean linear score obeys the error bound used in the pointwise
replacement estimate. -/
theorem replacement_mean_linear_le_budget (X : Experiment V n Δ ε l T) (i : V)
    {a : ℝ} (ha : 0 < a) (μ : Measure Ω) {U G : Ω → Space n}
    (hU : Measurable U) (hG : Measurable G)
    (hlawU : μ.map U = volume.withDensity (fun y => ENNReal.ofReal
      (mixtureDensity X.q (fun ω => Real.sqrt (physicalT l) • X.L i ω) (a • 1) y)))
    (hlawG : μ.map G = multivariateGaussian 0 (a • 1 + physicalT l • X.Z i))
    {J : CovMatrix n} (hJ : J.PosSemidef) (hJtwo : ((2 : ℝ) • 1 - J).PosSemidef) :
    (∫ ω, ⟪U ω - G ω, J.toEuclideanLin (G ω)⟫_ℝ ∂μ) ≤
      2 * (ε * X.Fstar i) := by
  refine (replacement_mean_linear_le X i ha μ hU hG hlawU hlawG hJ hJtwo).trans ?_
  have hbudget := (X.B₀_le_F i).trans (X.F_le_Fstar i)
  have hmul := mul_le_mul X.reg.t_eps hbudget (X.B₀_nonneg i) X.reg.eps_pos.le
  linarith only [hmul]

end Networks.HeatReplace
