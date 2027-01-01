import Six.HeatBlocksContraction
import Six.HeatBlocksLaw
import Six.RealStopVolume
import Networks.HeatDensityNormalize
import Networks.HeatFlowData
import Networks.HeatFaintScore
import Networks.HeatTransportKnothe

/-! The Gaussian logarithmic Sobolev bound for an actual finite mixture
of translates of diagonal Gaussian noise. The Fisher term uses the
relative score in the original coordinates of the observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Entropy
open Six.HeatBlocks Six.FineRotation
open scoped ENNReal RealInnerProductSpace

namespace Networks.Heat

variable {ι κ E : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis κ ℝ E) (q : Law ι) (x : ι → E) (Q S : κ → ℝ)

/-- Negative relative score in physical coordinates. The reference
variance of the kth coordinate is Q k + S k. -/
def diagonalNegRelativeScore (y : E) : E :=
  inverseRoot e S
      (ShiftLaw.score q (Six.FineDiagonal.centers e x S) (inverseRoot e S y)) -
    diag e (fun k => (Q k + S k)⁻¹) y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem positive_weights :
    (∀ i, 0 ≤ weight q E i) ∧ 0 < ∑ i, weight q E i := by
  constructor
  · intro i
    simpa [atom, Score.component] using atom_nonneg q (fun _ => (0 : E)) i 0
  · simpa [Entropy.pdf, Score.density, Score.component] using pdf_pos q (fun _ => (0 : E)) 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem score_continuous : Continuous (diagonalNegRelativeScore e q x Q S) := by
  obtain ⟨hw, hs⟩ := positive_weights (E := E) q
  have hc : Continuous (ShiftLaw.score q (Six.FineDiagonal.centers e x S)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (Score.negScore_hasFDerivAt (v := 1) _ y hw hs).continuousAt
  exact ((inverseRoot e S).continuous.comp (hc.comp (inverseRoot e S).continuous)).sub
    (diag e (fun k => (Q k + S k)⁻¹)).continuous

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem reading_component (hs : ∀ i, 0 < S i) (k : κ) (i : ι) (z : E) :
    ⟪e k, diagonalNegRelativeScore e q x Q S (x i + rootMap e S z)⟫ =
      Six.FineDiagonal.relative e q x Q S k i z := by
  rw [diagonalNegRelativeScore, inner_sub_right, inverseRoot, diag_inner, diag_inner]
  rw [show diag e (fun k => (Real.sqrt (S k))⁻¹) (x i + rootMap e S z) =
    Six.FineDiagonal.centers e x S i + z by
      change inverseRoot e S (x i + rootMap e S z) = _
      rw [map_add, inv_rootMap e S hs]
      rfl]
  rfl

private theorem reading_component_lp (k : κ) (i : ι) :
    MemLp (Six.FineDiagonal.relative e q x Q S k i) 2 (stdGaussian E) := by
  have hr : MemLp (fun z => ⟪e k, x i + rootMap e S z⟫) 2 (stdGaussian E) :=
    ((memLp_const (x i)).add
      ((IsGaussian.memLp_two_id (μ := stdGaussian E)).continuousLinearMap_comp
        (rootMap e S))).continuousLinearMap_comp (innerSL ℝ (e k))
  exact (component_lp e q x S k i).sub (hr.const_smul ((Q k + S k)⁻¹))

/-- The density of the noisy finite letter, expressed using standardized noise. -/
def diagonalMixturePdf (y : E) : ℝ :=
  (∏ k, Real.sqrt (S k))⁻¹ *
    Entropy.pdf q (Six.FineDiagonal.centers e x S) (inverseRoot e S y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem diagonalMixturePdf_pos (hs : ∀ k, 0 < S k) (y : E) :
    0 < diagonalMixturePdf e q x S y :=
  mul_pos (inv_pos.mpr (Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (hs k))) (pdf_pos _ _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem diagonalMixturePdf_continuous : Continuous (diagonalMixturePdf e q x S) := by
  unfold diagonalMixturePdf Entropy.pdf Score.density Score.component
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem mixture_negLog_fderiv (hs : ∀ k, 0 < S k) (y : E) :
    HasFDerivAt (fun z => -Real.log (diagonalMixturePdf e q x S z))
      (innerSL ℝ (inverseRoot e S
        (ShiftLaw.score q (Six.FineDiagonal.centers e x S) (inverseRoot e S y)))) y := by
  obtain ⟨hw, hsum⟩ := positive_weights (E := E) q
  have hd := (Score.negLog_hasFDerivAt (v := 1) (Six.FineDiagonal.centers e x S)
    (inverseRoot e S y) hw hsum).comp y (inverseRoot e S).hasFDerivAt
  have he (z : E) : -Real.log (diagonalMixturePdf e q x S z) =
      -(Real.log ((∏ k, Real.sqrt (S k))⁻¹)) +
        -Real.log (Entropy.pdf q (Six.FineDiagonal.centers e x S) (inverseRoot e S z)) := by
    rw [diagonalMixturePdf, Real.log_mul
      (inv_ne_zero (Finset.prod_pos (fun k _ => Real.sqrt_pos.mpr (hs k))).ne')
      (pdf_pos _ _ _).ne', neg_add]
  simp_rw [he]
  convert hd.const_add (-(Real.log ((∏ k, Real.sqrt (S k))⁻¹))) using 1
  · rfl
  · ext z
    exact diag_symm e _ _ _

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The finite Gaussian observation law has the standardized density
with its physical-coordinate Jacobian. -/
theorem diagonalMixturePdf_law (hs : ∀ k, 0 < S k) :
    law e q x S = volume.withDensity (fun y => ENNReal.ofReal (diagonalMixturePdf e q x S y)) := by
  let X := Six.FineDiagonal.centers e x S
  have hx : Measurable X := measurable_of_finite _
  have hp : Measurable (Entropy.pdf q X) := by
    unfold Entropy.pdf Score.density Score.component
    fun_prop
  have he : Smoothed.density q.dist X = Entropy.pdf q X := by
    funext y
    change _ = ∑ i, atom q X i y
    simp only [GaussianBlock.atom_eq, Smoothed.density, Law.integral_dist, smul_eq_mul]
  have hr : law e q x S =
      ((q.dist.prod (stdGaussian E)).map (fun w : ι × E => X w.1 + w.2)).map (rootMap e S) := by
    have hm : Measurable (fun w : ι × E => X w.1 + w.2) :=
      (hx.comp measurable_fst).add measurable_snd
    rw [Measure.map_map (rootMap e S).continuous.measurable hm, law]
    congr 1
    funext w
    simp only [Function.comp_apply, map_add, X, Six.FineDiagonal.centers]
    change x w.1 + rootMap e S w.2 = rootMap e S (inverseRoot e S (x w.1)) + rootMap e S w.2
    rw [rootMap_inv e S hs]
  rw [hr, Smoothed.observation_law hx, he]
  exact Six.EntranceReal.Stop.map_volume_density e S hs hp


theorem diagonalNegRelativeScore_integrable (hs : ∀ i, 0 < S i) :
    Integrable (fun y => ‖diagonalNegRelativeScore e q x Q S y‖ ^ 2)
      (law e q x S) := by
  let f (y : E) := ‖diagonalNegRelativeScore e q x Q S y‖ ^ 2
  let read (w : ι × E) := x w.1 + rootMap e S w.2
  have hf : Measurable f := ((score_continuous e q x Q S).norm.pow 2).measurable
  have hr : Measurable read := ((measurable_of_finite x).comp measurable_fst).add
    ((rootMap e S).continuous.measurable.comp measurable_snd)
  change Integrable f ((q.dist.prod (stdGaussian E)).map read)
  apply (integrable_map_measure hf.aestronglyMeasurable hr.aemeasurable).mpr
  refine (integrable_prod_iff (hf.comp hr).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun i => ?_), Integrable.of_finite⟩
  have he (z : E) : f (read (i, z)) = ∑ k, Six.FineDiagonal.relative e q x Q S k i z ^ 2 := by
    change ‖diagonalNegRelativeScore e q x Q S (read _)‖ ^ 2 = _
    rw [← e.sum_sq_inner_right]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (fun r : ℝ => r ^ 2) (reading_component e q x Q S hs k i z)
  simp_rw [Function.comp_apply, he]
  exact integrable_finsetSum Finset.univ fun k _ => (reading_component_lp e q x Q S k i).integrable_sq

theorem diagonalNegRelativeScore_energy (hs : ∀ i, 0 < S i) :
    (∫ y, ‖diagonalNegRelativeScore e q x Q S y‖ ^ 2 ∂law e q x S) =
      ∑ k, Six.FineDiagonal.J e q x Q S k := by
  let f (y : E) := ‖diagonalNegRelativeScore e q x Q S y‖ ^ 2
  let read (w : ι × E) := x w.1 + rootMap e S w.2
  have hf : Measurable f := ((score_continuous e q x Q S).norm.pow 2).measurable
  have hr : Measurable read := ((measurable_of_finite x).comp measurable_fst).add
    ((rootMap e S).continuous.measurable.comp measurable_snd)
  have hi : Integrable f ((q.dist.prod (stdGaussian E)).map read) :=
    diagonalNegRelativeScore_integrable e q x Q S hs
  change (∫ y, f y ∂(q.dist.prod (stdGaussian E)).map read) = _
  rw [integral_map hr.aemeasurable hf.aestronglyMeasurable]
  change (∫ w, (f ∘ read) w ∂q.dist.prod (stdGaussian E)) = _
  rw [integral_prod _ ((integrable_map_measure hf.aestronglyMeasurable hr.aemeasurable).mp hi),
    Law.integral_dist]
  have he (i : ι) (z : E) :
      f (read (i, z)) = ∑ k, Six.FineDiagonal.relative e q x Q S k i z ^ 2 := by
    change ‖diagonalNegRelativeScore e q x Q S (read _)‖ ^ 2 = _
    rw [← e.sum_sq_inner_right]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (fun r : ℝ => r ^ 2) (reading_component e q x Q S hs k i z)
  simp_rw [Function.comp_apply, he, integral_finsetSum _ (fun k _ => (reading_component_lp e q x Q S k _).integrable_sq),
    smul_eq_mul, Finset.mul_sum, Six.FineDiagonal.J]
  exact Finset.sum_comm

/-- Gaussian logarithmic Sobolev for a finite mixture observed through diagonal
Gaussian noise. The reference and noise use the same orthonormal basis. -/
theorem gaussianLogSobolev_diagonal {c : ℝ}
    (hs : ∀ k, 0 < S k) (hB : ∀ k, 0 < Q k + S k) (hc : ∀ k, Q k + S k ≤ c) :
    (klDiv (law e q x S) (gaussian e (fun k => Q k + S k))).toReal ≤
      c / 2 * ∫ y, ‖diagonalNegRelativeScore e q x Q S y‖ ^ 2 ∂law e q x S := by
  rw [D_kl e q x Q S hs hB, ENNReal.toReal_ofReal (div_nonneg (D_nonneg e q x Q S hs hB) zero_le_two),
    diagonalNegRelativeScore_energy e q x Q S hs]
  linarith only [D_le_mul_J e q x Q S hs hB hc]

section Matrices

open Letters.Channel Matrix
variable {n : ℕ}

theorem diagonal_eigenbasis_apply {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (y : Space n) :
    diag hH.eigenvectorBasis hH.eigenvalues y = H.toEuclideanLin y := by
  apply hH.eigenvectorBasis.repr.injective
  ext k
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, diag_inner,
    ← (isSymmetric_toEuclideanLin_iff.mpr hH) (hH.eigenvectorBasis k) y]
  have hk : H.toEuclideanLin (hH.eigenvectorBasis k) =
      hH.eigenvalues k • hH.eigenvectorBasis k := by
    ext j
    exact congrFun (hH.mulVec_eigenvectorBasis k) j
  rw [hk, real_inner_smul_left]

/-- Passing to the diagonal presentation preserves the actual Gaussian law. -/
theorem gaussian_eq_multivariateGaussian_of_diag (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (B : Fin n → ℝ) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hB : ∀ k, 0 ≤ B k)
    (hdiag : ∀ y, diag b B y = H.toEuclideanLin y) :
    gaussian b B = multivariateGaussian (0 : Space n) H := by
  apply Measure.ext_of_charFun
  funext y
  have hr : rootMap b B (rootMap b B y) = diag b B y := by
    apply b.repr.injective
    ext k
    simp only [OrthonormalBasis.repr_apply_apply, rootMap, diag_inner, ← mul_assoc,
      Real.mul_self_sqrt (hB k)]
  have he : charFun (gaussian b B) y = charFun (stdGaussian (Space n)) (rootMap b B y) := by
    rw [gaussian, charFun_apply, charFun_apply, integral_map (rootMap b B).continuous.aemeasurable
      (by fun_prop)]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change Complex.exp (⟪rootMap b B z, y⟫ * Complex.I) =
        Complex.exp (⟪z, rootMap b B y⟫ * Complex.I)
      rw [rootMap, diag_symm]
  have hq : y ⬝ᵥ H *ᵥ y = ‖rootMap b B y‖ ^ 2 := by
    rw [← inner_toEuclideanCLM]
    change ⟪y, H.toEuclideanLin y⟫ = _
    rw [← hdiag y, ← hr, ← real_inner_self_eq_norm_sq]
    exact (diag_symm b (fun k => Real.sqrt (B k)) y (rootMap b B y)).symm
  rw [he, charFun_stdGaussian, charFun_multivariateGaussian hH, hq,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
  push_cast
  rfl

private theorem shifted_stdGaussian_diag (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (B : Fin n → ℝ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (hB : ∀ k, 0 ≤ B k) (hdiag : ∀ y, diag b B y = H.toEuclideanLin y) (m : Space n) :
    (stdGaussian (Space n)).map (fun z => m + rootMap b B z) = multivariateGaussian m H := by
  change (stdGaussian (Space n)).map ((fun z => m + z) ∘ rootMap b B) = _
  rw [← Measure.map_map (measurable_const_add m) (rootMap b B).continuous.measurable,
    ← gaussian, gaussian_eq_multivariateGaussian_of_diag b B hH hB hdiag,
    multivariateGaussian, multivariateGaussian]
  simp only [zero_add]
  rw [Measure.map_map (measurable_const_add m) (by fun_prop)]
  rfl

/-- Each atom contributes its translated Gaussian law in physical coordinates. -/
theorem diagonalLaw_eq_mixtureDensity_measure (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (w : Law ι) (X : ι → Space n) (B : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (hB : ∀ k, 0 ≤ B k)
    (hdiag : ∀ y, diag b B y = H.toEuclideanLin y) :
    law b w X B = volume.withDensity (fun y => ENNReal.ofReal (mixtureDensity w.prob X H y)) := by
  rw [mixtureDensity_measure X hH w.nonneg]
  have hr : Measurable (fun z : ι × Space n => X z.1 + rootMap b B z.2) :=
    ((measurable_of_finite X).comp measurable_fst).add
      ((rootMap b B).continuous.measurable.comp measurable_snd)
  ext s hs
  rw [law, Measure.map_apply hr hs, Measure.prod_apply (hr hs), ← Measure.sum_fintype,
    Measure.sum_apply _ hs, tsum_fintype]
  change (∫⁻ i, (stdGaussian (Space n)) ((fun z => X i + rootMap b B z) ⁻¹' s) ∂w.dist) = _
  simp only [Law.dist, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    tsum_fintype, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (by fun_prop : Measurable (fun z => X i + rootMap b B z)) hs,
    shifted_stdGaussian_diag b B hH.posSemidef hB hdiag]

/-- The diagonal and physical-coordinate densities agree pointwise. -/
theorem diagonalMixturePdf_eq_mixtureDensity (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (w : Law ι) (X : ι → Space n) (B : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (hB : ∀ k, 0 < B k)
    (hdiag : ∀ y, diag b B y = H.toEuclideanLin y) :
    diagonalMixturePdf b w X B = mixtureDensity w.prob X H := by
  have hc := diagonalMixturePdf_continuous b w X B
  have hd := (contDiff_mixtureDensity w.prob X H 0).continuous
  apply Measure.eq_of_ae_eq (μ := (volume : Measure (Space n))) _ hc hd
  have he := (withDensity_eq_iff_of_sigmaFinite hc.measurable.ennreal_ofReal.aemeasurable
    hd.measurable.ennreal_ofReal.aemeasurable).mp
    ((diagonalMixturePdf_law b w X B hB).symm.trans
      (diagonalLaw_eq_mixtureDensity_measure b w X B hH (fun k => (hB k).le) hdiag))
  filter_upwards [he] with y hy
  exact (ENNReal.ofReal_eq_ofReal_iff (diagonalMixturePdf_pos b w X B hB y).le
    (mixtureDensity_pos X hH w.nonneg w.total y).le).mp hy

/-- The mixture's negative score in channel coordinates is its Gaussian
precision applied to the difference from the posterior mean. -/
theorem score_eq_posterior {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (X : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (y : Space n) (i : Fin n) :
    HeatFlow.score p X H y i =
      (H⁻¹.toEuclideanLin (y - mixturePosteriorMean p X H X y)) i := by
  let f := mixtureDensity p X H y
  let a (ω : Ω) := p ω * gaussianDensity H (y - X ω)
  have hf : f ≠ 0 := (mixtureDensity_pos X hH hp hp1 y).ne'
  have he : (∑ ω, a ω • (y - X ω)) = f • (y - mixturePosteriorMean p X H X y) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change f • y - (∑ ω, a ω • X ω) = f • y - f • (f⁻¹ • ∑ ω, a ω • X ω)
    rw [smul_smul, mul_inv_cancel₀ hf, one_smul]
  unfold HeatFlow.score HeatFlow.pdfGrad
  rw [neg_neg]
  calc
    _ = (H⁻¹.toEuclideanLin (∑ ω, a ω • (y - X ω))) i / f := by
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    _ = _ := by
      rw [he, map_smul, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hf]

/-- The coordinate score difference is the gradient of the negative
log density ratio for the physical mixture and Gaussian reference. -/
theorem hasFDerivAt_negLog_densityRatio {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (X : Ω → Space n)
    {H K : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (hK : K.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (y : Space n) :
    HasFDerivAt (fun z => -Real.log (mixtureDensity p X H z / gaussianDensity K z))
      (innerSL ℝ (WithLp.toLp 2 (fun i =>
        HeatFlow.score p X H y i - HeatFlow.componentScore K y i) : Space n)) y := by
  have he (z : Space n) : -Real.log (mixtureDensity p X H z / gaussianDensity K z) =
      -Real.log (mixtureDensity p X H z) + Real.log (gaussianDensity K z) := by
    rw [Real.log_div (mixtureDensity_pos X hH hp hp1 z).ne'
      (gaussianDensity_pos hK z).ne', neg_sub, sub_eq_add_neg, add_comm]
  simp_rw [he]
  have hd := (hasFDerivAt_log_mixtureDensity X hH hp hp1 y).neg.add
    (hasFDerivAt_log_gaussianDensity hK y)
  rw [← map_neg, ← map_add, ← map_neg, neg_sub, ← sub_eq_add_neg] at hd
  have hvec : (WithLp.toLp 2 (fun i =>
      HeatFlow.score p X H y i - HeatFlow.componentScore K y i) : Space n) =
      H⁻¹.toEuclideanLin (y - mixturePosteriorMean p X H X y) - K⁻¹.toEuclideanLin y := by
    ext i
    change HeatFlow.score p X H y i - HeatFlow.componentScore K y i =
      (H⁻¹.toEuclideanLin (y - mixturePosteriorMean p X H X y)) i -
        (K⁻¹.toEuclideanLin y) i
    rw [score_eq_posterior X hH hp hp1 y i]
    rfl
  rw [hvec]
  exact hd

theorem diagonalNegScore_eq_posterior (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (w : Law ι) (X : ι → Space n) (B : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (hB : ∀ k, 0 < B k)
    (hdiag : ∀ y, diag b B y = H.toEuclideanLin y) (y : Space n) :
    inverseRoot b B (ShiftLaw.score w (Six.FineDiagonal.centers b X B) (inverseRoot b B y)) =
      H⁻¹.toEuclideanLin (y - mixturePosteriorMean w.prob X H X y) := by
  have hd := mixture_negLog_fderiv b w X B hB y
  rw [diagonalMixturePdf_eq_mixtureDensity b w X B hH hB hdiag] at hd
  have hm := (hasFDerivAt_log_mixtureDensity X hH w.nonneg w.total y).neg
  apply (innerSL_inj (𝕜 := ℝ)).mp
  rw [← neg_sub, map_neg, map_neg]
  exact hd.unique hm

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Gaussian logarithmic Sobolev for a finite mixture with arbitrary positive
noise covariance, relative to a standard Gaussian. -/
theorem gaussianLogSobolev_std_cov {p : ι → ℝ} (X : ι → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    densityKL (mixtureDensity p X H) (gaussianDensity 1) ≤ (1 / 2) *
      ∫ y, mixtureDensity p X H y *
        (∑ i, (HeatFlow.score p X H y i - HeatFlow.componentScore 1 y i)^2) := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let b := hH.isHermitian.eigenvectorBasis
  let S := hH.isHermitian.eigenvalues
  let Q : Fin n → ℝ := fun k => 1 - S k
  let w : Law ι := ⟨p, hp, hp1⟩
  have hs : ∀ k, 0 < S k := hH.eigenvalues_pos
  have hsum : ∀ k, Q k + S k = 1 := fun k => sub_add_cancel _ _
  have hdiag : ∀ y, diag b S y = H.toEuclideanLin y := diagonal_eigenbasis_apply hH.isHermitian
  have hG : gaussian b (fun k => Q k + S k) = multivariateGaussian (0 : Space n) (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp_rw [hsum]
    apply gaussian_eq_multivariateGaussian_of_diag b _ PosSemidef.one (fun _ => zero_le_one)
    intro y
    rw [diag_const, one_smul]
    simp
  have hM := diagonalLaw_eq_mixtureDensity_measure b w X S hH (fun k => (hs k).le) hdiag
  have HLSI := gaussianLogSobolev_diagonal b w X Q S (c := 1) hs
    (fun k => (hsum k).symm ▸ zero_lt_one) (fun k => (hsum k).symm ▸ le_rfl)
  rw [hG, hM] at HLSI
  change (klDiv (Capacity.NoiseComparison.densityMeasure (mixtureDensity p X H))
    (multivariateGaussian (0 : Space n) (1 : Matrix (Fin n) (Fin n) ℝ))).toReal ≤ _ at HLSI
  rw [(mixture_density_klDiv X hH 0 Matrix.PosDef.one hp hp1).2] at HLSI
  simp only [sub_zero] at HLSI
  rw [integral_withDensity_eq_integral_toReal_smul
    (contDiff_mixtureDensity p X H 0).continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at HLSI
  simp only [ENNReal.toReal_ofReal (mixtureDensity_pos X hH hp hp1 _).le, smul_eq_mul] at HLSI
  have he (y : Space n) : ‖diagonalNegRelativeScore b w X Q S y‖ ^ 2 =
      ∑ i, (HeatFlow.score p X H y i - HeatFlow.componentScore 1 y i)^2 := by
    rw [diagonalNegRelativeScore, diagonalNegScore_eq_posterior b w X S hH hs hdiag]
    simp_rw [hsum, inv_one, diag_const, one_smul, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₁ := score_eq_posterior X hH hp hp1 y i
    simpa [Real.norm_eq_abs, sq_abs, HeatFlow.componentScore, w] using
      congrArg (fun r : ℝ => (r - y i)^2) h₁.symm
  simpa only [he] using HLSI

end Matrices

end Networks.Heat
