import Capacity.GaussianEntropy
import Capacity.Probe

noncomputable section

namespace Capacity.NoiseComparison

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open Letters.Channel Letters.Smoothed
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {n : ℕ}

def densityMeasure (f : Space n → ℝ) : Measure (Space n) :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem densityMeasure_map (L : Space n ≃ₗ[ℝ] Space n)
    (f : Space n → ℝ) (hf : Measurable f) :
    (densityMeasure f).map L =
      densityMeasure (fun y => f (L.symm y) / |L.toLinearMap.det|) := by
  let g := fun y => ENNReal.ofReal (f (L.symm y))
  have hl : L.toLinearMap.det ≠ 0 := L.isUnit_det'.ne_zero
  have hm : Measurable L := L.toLinearMap.continuous_of_finiteDimensional.measurable
  have hg : Measurable g :=
    (hf.comp L.symm.toLinearMap.continuous_of_finiteDimensional.measurable).ennreal_ofReal
  have hmap : (densityMeasure f).map L = (volume.map L).withDensity g := by
    ext s hs
    rw [Measure.map_apply hm hs, densityMeasure, withDensity_apply _ (hm hs),
      withDensity_apply _ hs, setLIntegral_map hs hg hm]
    simp [g]
  rw [hmap]
  change ((volume.map L.toLinearMap).withDensity g) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hl, abs_inv,
    withDensity_smul_measure, ← withDensity_smul _ hg]
  congr 1
  funext y
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  exact mul_comm _ _

/-- Differential entropy of a law on Euclidean space, in Lebesgue units. -/
def differentialEntropy (ρ : Measure (Space n)) : ℝ :=
  ∫ x, -Real.log (ρ.rnDeriv volume x).toReal ∂ρ

theorem entropy_density {f : Space n → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 < f x) :
    differentialEntropy (densityMeasure f) = ∫ x, -Real.log (f x) ∂densityMeasure f := by
  apply integral_congr_ae
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Measure.rnDeriv_withDensity volume hf.ennreal_ofReal] with x hx
  rw [densityMeasure, hx, ENNReal.toReal_ofReal (hp x).le]

private theorem kl_density {f g : Space n → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfp : ∀ x, 0 < f x) (hgp : ∀ x, 0 < g x)
    [IsProbabilityMeasure (densityMeasure f)] [IsProbabilityMeasure (densityMeasure g)]
    (hi : Integrable (fun x => -Real.log (f x)) (densityMeasure f))
    (hj : Integrable (fun x => -Real.log (g x)) (densityMeasure f)) :
    klDiv (densityMeasure f) (densityMeasure g) ≠ ∞ ∧
      (klDiv (densityMeasure f) (densityMeasure g)).toReal =
        (∫ x, -Real.log (g x) ∂densityMeasure f) - differentialEntropy (densityMeasure f) := by
  have hac : densityMeasure f ≪ volume := withDensity_absolutelyContinuous _ _
  have hn : ∀ᵐ x ∂(volume : Measure (Space n)), ENNReal.ofReal (g x) ≠ 0 :=
    ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hgp x)).ne'
  have ha : densityMeasure f ≪ densityMeasure g :=
    hac.trans (withDensity_absolutelyContinuous' hg.ennreal_ofReal.aemeasurable hn)
  have he : llr (densityMeasure f) (densityMeasure g) =ᵐ[densityMeasure f]
      fun x => -Real.log (g x) - -Real.log (f x) := by
    apply hac.ae_le
    filter_upwards [Measure.rnDeriv_withDensity volume hf.ennreal_ofReal,
      Measure.rnDeriv_withDensity_right (densityMeasure f) volume
        hg.ennreal_ofReal.aemeasurable hn (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)]
      with x hx hy
    change Real.log (((densityMeasure f).rnDeriv (densityMeasure g)) x).toReal = _
    change Real.log (((densityMeasure f).rnDeriv
      (volume.withDensity (fun y => ENNReal.ofReal (g y)))) x).toReal = _
    rw [hy]
    unfold densityMeasure
    rw [hx, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hgp x).le, ENNReal.toReal_ofReal (hfp x).le,
      Real.log_mul (inv_ne_zero (hgp x).ne') (hfp x).ne', Real.log_inv]
    ring
  refine ⟨klDiv_ne_top ha ((hj.sub hi).congr he.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq ha (by simp), integral_congr_ae he,
    integral_sub hj hi, entropy_density hf hfp]

theorem gaussian_density {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.PosDef) :
    ∃ g : Space n → ℝ, Measurable g ∧ (∀ x, 0 < g x) ∧
      multivariateGaussian 0 J = densityMeasure g ∧
      ∀ x, -Real.log (g x) =
        ⟪J⁻¹.toEuclideanLin x, x⟫ / 2 +
          (n : ℝ) / 2 * Real.log (2 * Real.pi) + Real.log J.det / 2 := by
  let A := CFC.sqrt J
  have ha : Aᴴ = A := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)).1.eq
  have haa : A * A = J := CFC.sqrt_mul_sqrt_self J hJ.posSemidef.nonneg
  have hd : A.det ^ 2 = J.det := by rw [sq, ← det_mul, haa]
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr fun hz => by
    have := hJ.det_pos
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hd
    linarith
  have hdet : A.toEuclideanLin.det = A.det := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  let L := A.toEuclideanLin.equivOfDetNeZero (hdet ▸ hu.ne_zero)
  have he : L.symm.toLinearMap = A⁻¹.toEuclideanLin := by
    apply LinearMap.ext
    intro x
    change L.symm x = _
    apply L.injective
    rw [L.apply_symm_apply]
    change x = A.toEuclideanLin (A⁻¹.toEuclideanLin x)
    rw [← LinearMap.comp_apply, ← toLpLin_mul 2 2 2, Matrix.mul_nonsing_inv _ hu]
    exact (LinearMap.id_apply x).symm.trans (congrArg (fun f : Space n →ₗ[ℝ] Space n => f x)
      (toLpLin_one 2).symm)
  have hia : (A⁻¹)ᴴ = A⁻¹ := by rw [conjTranspose_nonsing_inv, ha]
  have hii : A⁻¹ * A⁻¹ = J⁻¹ := by
    apply Eq.symm
    apply Matrix.inv_eq_right_inv
    rw [← haa, mul_assoc A A, ← mul_assoc A A⁻¹ A⁻¹, Matrix.mul_nonsing_inv _ hu,
      one_mul, Matrix.mul_nonsing_inv _ hu]
  have hn (x : Space n) : ‖L.symm x‖ ^ 2 = ⟪J⁻¹.toEuclideanLin x, x⟫ := by
    change ‖L.symm.toLinearMap x‖ ^ 2 = _
    rw [he, ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
      ← LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint, hia,
      ← toLpLin_mul 2 2 2, hii]
  let g := fun x => Letters.GaussianList.pdf 1 (L.symm x) / |L.toLinearMap.det|
  have hg : Measurable g := ((Letters.GaussianList.continuous_pdf (E := Space n) 1).measurable.comp
    L.symm.toLinearMap.continuous_of_finiteDimensional.measurable).div_const _
  have hp : ∀ x, 0 < g x := fun x =>
    div_pos (Letters.GaussianList.pdf_pos one_pos _) (abs_pos.mpr L.isUnit_det'.ne_zero)
  refine ⟨g, hg, hp, ?_, ?_⟩
  · rw [← densityMeasure_map L _ (Letters.GaussianList.continuous_pdf 1).measurable]
    change multivariateGaussian 0 J = (Letters.GaussianList.gaussian (Space n) 1).map L
    rw [Letters.GaussianList.gaussian_one]
    exact (Capacity.Channel.law_gaussianInput J).map_eq.symm
  · intro x
    have hd' : Real.log |L.toLinearMap.det| = Real.log J.det / 2 := by
      change Real.log |A.toEuclideanLin.det| = _
      rw [hdet, ← hd, Real.log_pow, Real.log_abs]
      ring
    dsimp only [g]
    rw [Real.log_div (Letters.GaussianList.pdf_pos one_pos _).ne'
        (abs_ne_zero.mpr L.isUnit_det'.ne_zero),
      Letters.GaussianList.pdf, Real.log_div (Real.exp_pos _).ne'
        (show Letters.GaussianList.mass (Space n) 1 ≠ 0 by unfold Letters.GaussianList.mass; positivity),
      Real.log_exp, hn, hd', Letters.GaussianList.mass, Real.log_rpow (by positivity)]
    simp only [Space, finrank_euclideanSpace, Fintype.card_fin, mul_one]
    ring

private theorem abs_quad_le (A : Matrix (Fin n) (Fin n) ℝ) (x : Space n) :
    |⟪A.toEuclideanLin x, x⟫| ≤ ‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ ^ 2 := by
  calc
    _ ≤ ‖A.toEuclideanLin x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x) (norm_nonneg _)

private theorem integrable_quad {ρ : Measure (Space n)}
    (hi : Integrable (fun x => ‖x‖ ^ 2) ρ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun x => ⟪A.toEuclideanLin x, x⟫) ρ := by
  refine (hi.const_mul ‖toEuclideanCLM (𝕜 := ℝ) A‖).mono' ?_ (ae_of_all _ (abs_quad_le A))
  exact (A.toEuclideanLin.continuous_of_finiteDimensional.inner continuous_id).aestronglyMeasurable

theorem kl_reference {f : Space n → ℝ} (hf : Measurable f) (hp : ∀ x, 0 < f x)
    [IsProbabilityMeasure (densityMeasure f)]
    (hi : Integrable (fun x => -Real.log (f x)) (densityMeasure f))
    (hm : Integrable (fun x => ‖x‖ ^ 2) (densityMeasure f))
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.PosDef) :
    klDiv (densityMeasure f) (multivariateGaussian 0 J) ≠ ∞ ∧
    2 * (klDiv (densityMeasure f) (multivariateGaussian 0 J)).toReal =
      (∫ x, ⟪J⁻¹.toEuclideanLin x, x⟫ ∂densityMeasure f) +
      (n : ℝ) * Real.log (2 * Real.pi) + Real.log J.det -
      2 * differentialEntropy (densityMeasure f) := by
  obtain ⟨g, hg, hgp, hG, he⟩ := gaussian_density hJ
  let : IsProbabilityMeasure (densityMeasure g) := hG ▸ inferInstance
  rw [hG]
  let c := (n : ℝ) / 2 * Real.log (2 * Real.pi) + Real.log J.det / 2
  have he' : (fun x => -Real.log (g x)) = fun x => ⟪J⁻¹.toEuclideanLin x, x⟫ / 2 + c := by
    funext x
    rw [he]
    ring
  have hq := (integrable_quad hm J⁻¹).div_const 2
  have hj : Integrable (fun x => -Real.log (g x)) (densityMeasure f) :=
    he'.symm ▸ hq.add (integrable_const c)
  obtain ⟨hk, hkl⟩ := kl_density hf hg hp hgp hi hj
  refine ⟨hk, ?_⟩
  rw [hkl, he', integral_add hq (integrable_const c), integral_div, integral_const, probReal_univ, one_smul]
  dsimp [c]
  ring

private theorem trace_product_nonneg {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let R := CFC.sqrt B
  have hh : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1.eq
  have he : R * R = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  rw [← he, trace_mul_cycle']
  simpa only [hh, mul_assoc] using (hA.conjTranspose_mul_mul_same R).trace_nonneg

private theorem log_det_le {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.PosDef) :
    Real.log J.det ≤ J.trace - n := by
  rw [hJ.isHermitian.det_eq_prod_eigenvalues, hJ.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hJ.eigenvalues_pos i).ne')]
  calc
    _ ≤ ∑ i : Fin n, (hJ.isHermitian.eigenvalues i - 1) :=
      Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hJ.eigenvalues_pos i)
    _ = _ := by simp [Finset.sum_sub_distrib]

private theorem posDef_of_le {J K : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.PosDef) (hJK : J ≤ K) : K.PosDef := by
  have h := hJ.add_posSemidef (sub_nonneg.mpr hJK).posSemidef
  simpa using h

private theorem scalar_posDef {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [← diagonal_one, ← diagonal_smul]
  exact posDef_diagonal_iff.mpr fun _ => by simpa using hv

private theorem scalar_inv {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = v⁻¹ • 1 := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv.ne', one_smul, one_mul]

private theorem scalar_le_inv_order {J : Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ} (hv : 0 < v) (hvJ : v • 1 ≤ J) :
    J⁻¹ ≤ (v • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
  have hJ := posDef_of_le (scalar_posDef hv) hvJ
  let A := CFC.sqrt J
  have ha : Aᴴ = A := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)).1.eq
  have haa : A * A = J := CFC.sqrt_mul_sqrt_self J hJ.posSemidef.nonneg
  have hd : A.det ^ 2 = J.det := by rw [sq, ← det_mul, haa]
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr fun hz => by
    have := hJ.det_pos
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hd
    linarith
  have hii : A⁻¹ * A⁻¹ = J⁻¹ := by
    apply Eq.symm
    apply Matrix.inv_eq_right_inv
    rw [← haa, mul_assoc A A, ← mul_assoc A A⁻¹ A⁻¹, Matrix.mul_nonsing_inv _ hu,
      one_mul, Matrix.mul_nonsing_inv _ hu]
  have hh := ((sub_nonneg.mpr hvJ).posSemidef).conjTranspose_mul_mul_same A⁻¹
  rw [conjTranspose_nonsing_inv, ha, mul_sub, sub_mul, ← haa,
    ← mul_assoc A⁻¹ A A, Matrix.nonsing_inv_mul _ hu, one_mul, Matrix.mul_nonsing_inv _ hu,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, hii] at hh
  have hscaled := hh.smul (inv_nonneg.mpr hv.le)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hv.ne', one_smul] at hscaled
  rw [scalar_inv hv, ← sub_nonneg]
  exact hscaled.nonneg

private theorem reference_trace {J C : Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ} (hv : 0 < v) (hvJ : v • 1 ≤ J) (hJC : J ≤ C) :
    Real.log J.det + (J⁻¹ * C).trace ≤
      Real.log (v • (1 : Matrix (Fin n) (Fin n) ℝ)).det +
        ((v • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * C).trace := by
  have hV : (v • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := scalar_posDef hv
  have hJ := posDef_of_le hV hvJ
  have hi := scalar_le_inv_order hv hvJ
  have hp := trace_product_nonneg (sub_nonneg.mpr hi).posSemidef (sub_nonneg.mpr hJC).posSemidef
  rw [sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub] at hp
  have hJinv := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ.det_pos.ne')
  rw [hJinv, trace_one, Fintype.card_fin, scalar_inv hv, Matrix.smul_mul, one_mul, trace_smul] at hp
  have hs : (v⁻¹ • J).PosDef := by
    apply (hJ.posSemidef.smul (inv_nonneg.mpr hv.le)).posDef_iff_det_ne_zero.mpr
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hv.ne')) hJ.det_pos.ne'
  have hl := log_det_le hs
  rw [det_smul, Real.log_mul (pow_ne_zero _ (inv_ne_zero hv.ne')) hJ.det_pos.ne',
    Real.log_pow, Real.log_inv, trace_smul] at hl
  rw [det_smul, det_one, mul_one, Real.log_pow, scalar_inv hv]
  simp only [Matrix.smul_mul, one_mul, trace_smul, Fintype.card_fin, smul_eq_mul] at hp hl ⊢
  linarith

/-- Covariance matrix in the channel's standard Euclidean coordinates. -/
def covarianceMatrix (ρ : Measure (Space n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => covarianceBilin ρ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem quadratic_moment {ρ : Measure (Space n)} [IsProbabilityMeasure ρ]
    (hm : Integrable (fun x => ‖x‖ ^ 2) ρ) (hc : ρ[id] = 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ x, ⟪A.toEuclideanLin x, x⟫ ∂ρ) = (A * covarianceMatrix ρ).trace := by
  have hm' := (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr hm
  have hcov (i j : Fin n) : covarianceMatrix ρ i j = ∫ x : Space n, x i * x j ∂ρ := by
    rw [covarianceMatrix, covarianceBilin_apply hm', hc]
    simp [EuclideanSpace.inner_single_left]
  have hi (i j : Fin n) : Integrable (fun x : Space n => x i * x j) ρ := by
    let L (k : Fin n) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k
    exact (hm'.continuousLinearMap_comp (L i)).integrable_mul
      (hm'.continuousLinearMap_comp (L j))
  have he (x : Space n) : ⟪A.toEuclideanLin x, x⟫ =
      ∑ i : Fin n, ∑ j : Fin n, A i j * (x j * x i) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply, mulVec,
      dotProduct, Finset.mul_sum]
    congr 1
    funext i
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  trans ∑ i : Fin n, ∫ x : Space n, ∑ j : Fin n, A i j * (x j * x i) ∂ρ
  · exact integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => (hi j i).const_mul (A i j)))
  simp only [trace, diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  trans ∑ j : Fin n, ∫ x : Space n, A i j * (x j * x i) ∂ρ
  · exact integral_finsetSum Finset.univ (fun j _ => (hi j i).const_mul (A i j))
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hcov]

private theorem reference_entropy {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.PosDef) :
    2 * differentialEntropy (multivariateGaussian 0 J) =
      (n : ℝ) * (1 + Real.log (2 * Real.pi)) + Real.log J.det := by
  obtain ⟨g, hg, hp, he, hlog⟩ := gaussian_density hJ
  let G := multivariateGaussian (0 : Space n) J
  have hG : G = densityMeasure g := he
  have hm : Integrable (fun x : Space n => ‖x‖ ^ 2) G :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  have hx : covarianceMatrix G = J := by
    ext i j
    rw [covarianceMatrix, covarianceBilin_multivariateGaussian hJ.posSemidef]
    simp [dotProduct, mulVec, EuclideanSpace.single]
  have hq := quadratic_moment hm (integral_id_multivariateGaussian (μ := (0 : Space n)) (S := J)) J⁻¹
  rw [hx, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ.det_pos.ne'),
    trace_one, Fintype.card_fin] at hq
  have helt : differentialEntropy G = ∫ x, -Real.log (g x) ∂G := by
    rw [hG, entropy_density hg hp]
  change 2 * differentialEntropy G = _
  rw [helt]
  let c := (n : ℝ) / 2 * Real.log (2 * Real.pi) + Real.log J.det / 2
  have he' : (fun x => -Real.log (g x)) =
      fun x => ⟪J⁻¹.toEuclideanLin x, x⟫ / 2 + c := by
    funext x
    rw [hlog]
    dsimp [c]
    ring
  have hi := (integrable_quad hm J⁻¹).div_const 2
  rw [he', integral_add hi (integrable_const c), integral_div, hq, integral_const, probReal_univ, one_smul]
  dsimp [c]
  ring


theorem gaussian_entropy (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.PosDef) :
    2 * differentialEntropy (multivariateGaussian 0 J) =
      2 * Letters.OutputDivergence.noise n + Real.log J.det := by
  rw [reference_entropy hJ, Letters.OutputDivergence.noise_eq]
  ring

open Letters.Entropy
variable {ι : Type} [Fintype ι]

/-- The law of `√t • z + √v • G`, with independent standard Gaussian noise. -/
def noiseLaw (p : Law ι) (z : ι → Space n) (t v : ℝ) : Measure (Space n) :=
  (Letters.InformationDerivative.output p (Real.sqrt (t / v) • z)).map (fun x => Real.sqrt v • x)

instance noiseLaw_probability (p : Law ι) (z : ι → Space n) (t v : ℝ) :
    IsProbabilityMeasure (noiseLaw p z t v) := by
  let : IsProbabilityMeasure (Letters.InformationDerivative.output p (Real.sqrt (t / v) • z)) := Letters.InformationDerivative.output_probability _ _
  exact (Measure.isProbabilityMeasure_map_iff (show Measurable
    (fun x : Space n => Real.sqrt v • x) by fun_prop).aemeasurable).mpr inferInstance

theorem scale_gaussian {v : ℝ} (hv : 0 < v) :
    (stdGaussian (Space n)).map (fun x => Real.sqrt v • x) =
      multivariateGaussian (0 : Space n) (v • 1) := by
  have hs : CFC.sqrt (v • (1 : Matrix (Fin n) (Fin n) ℝ)) = Real.sqrt v • 1 := by
    refine (CFC.sqrt_eq_iff _ _ (scalar_posDef (n := n) hv).posSemidef.nonneg
      (scalar_posDef (n := n) (Real.sqrt_pos.mpr hv)).posSemidef.nonneg).2 ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, ← pow_two, Real.sq_sqrt hv.le]
  rw [multivariateGaussian]
  simp only [hs, zero_add]
  congr 1
  funext x
  change Real.sqrt v • x = (Real.sqrt v • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x
  rw [map_smul, LinearMap.smul_apply, show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin =
    LinearMap.id from toLpLin_one 2, LinearMap.id_apply]

private theorem noiseLaw_kl_scalar (p : Law ι) (z : ι → Space n)
    {t v : ℝ} (hv : 0 < v) :
    klDiv (noiseLaw p z t v) (multivariateGaussian 0 (v • 1)) =
      klDiv (Letters.InformationDerivative.output p (Real.sqrt (t / v) • z)) (stdGaussian (Space n)) := by
  let ρ := Letters.InformationDerivative.output p (Real.sqrt (t / v) • z)
  let : IsProbabilityMeasure ρ := Letters.InformationDerivative.output_probability _ _
  have hf : Measurable (fun x : Space n => Real.sqrt v • x) := by fun_prop
  have hg : Measurable (fun x : Space n => (Real.sqrt v)⁻¹ • x) := by fun_prop
  have hs := (Real.sqrt_pos.mpr hv).ne'
  change klDiv (ρ.map _) _ = _
  rw [← scale_gaussian hv]
  refine le_antisymm (klDiv_map_le _ _ hf) ?_
  have h := klDiv_map_le (ρ.map (fun x => Real.sqrt v • x))
    ((stdGaussian (Space n)).map (fun x => Real.sqrt v • x)) hg
  rw [Measure.map_map hg hf, Measure.map_map hg hf] at h
  simpa only [Function.comp_def, smul_smul, inv_mul_cancel₀ hs, one_smul, Measure.map_id'] using h

section FiniteLaw

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem noiseLaw_eq (p : Law ι) (z : ι → Space n) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) :
    noiseLaw p z t v = (p.dist.prod (stdGaussian (Space n))).map
      (fun q => Real.sqrt t • z q.1 + Real.sqrt v • q.2) := by
  have hm : Measurable (fun q : ι × Space n => (Real.sqrt (t / v) • z) q.1 + q.2) :=
    ((measurable_of_finite (Real.sqrt (t / v) • z)).comp measurable_fst).add measurable_snd
  rw [noiseLaw, Capacity.Probe.output_eq, Measure.map_map (by fun_prop) hm]
  congr 1
  funext q
  simp only [Function.comp_apply, Pi.smul_apply, smul_add, smul_smul]
  rw [Real.sqrt_div ht, mul_comm (Real.sqrt v), div_mul_cancel₀ _ (Real.sqrt_pos.mpr hv).ne']


private theorem noiseLaw_density (p : Law ι) (z : ι → Space n) {t v : ℝ} (hv : 0 < v) :
    ∃ f : Space n → ℝ, Measurable f ∧ (∀ x, 0 < f x) ∧
      noiseLaw p z t v = densityMeasure f ∧
      Integrable (fun x => -Real.log (f x)) (noiseLaw p z t v) ∧
      Integrable (fun x => ‖x‖ ^ 2) (noiseLaw p z t v) := by
  let w : ι → Space n := Real.sqrt (t / v) • z
  let ν := Letters.InformationDerivative.output p w
  let : IsProbabilityMeasure ν := Letters.InformationDerivative.output_probability _ _
  let f₀ := density p.dist w
  have hw : Measurable w := measurable_of_finite _
  have hf := measurable_density (μ := p.dist) hw
  have hp := density_pos (μ := p.dist) hw
  have hν : ν = densityMeasure f₀ := by
    unfold ν
    rw [Capacity.Probe.output_eq p w, observation_law hw]
    rfl
  have hi : Integrable (fun i => ‖w i‖ ^ 2) p.dist := Integrable.of_finite
  have hlog : Integrable (fun x => -Real.log (f₀ x)) ν := by
    rw [hν, densityMeasure, integrable_withDensity_iff_integrable_smul'
      hf.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hp _).le] using integrable_entropy hw hi
  have hsq : Integrable (fun x => ‖x‖ ^ 2) ν := by
    have hme : Measurable (fun q : ι × Space n => w q.1 + q.2) :=
      (hw.comp measurable_fst).add measurable_snd
    rw [show ν = (p.dist.prod (stdGaussian (Space n))).map (fun q => w q.1 + q.2)
      from Capacity.Probe.output_eq p w]
    apply (integrable_map_measure (g := fun x : Space n => ‖x‖ ^ 2)
      (by fun_prop) hme.aemeasurable).mpr
    have h₁ := (memLp_two_iff_integrable_sq_norm
      (hw.comp (measurable_fst (β := Space n))).aestronglyMeasurable).mpr
      (hi.comp_fst (stdGaussian (Space n)))
    have h₂ : MemLp (fun q : ι × Space n => q.2) 2 (p.dist.prod (stdGaussian (Space n))) :=
      IsGaussian.memLp_two_id.comp_measurePreserving measurePreserving_snd
    exact (memLp_two_iff_integrable_sq_norm
      ((hw.comp measurable_fst).add measurable_snd).aestronglyMeasurable).mp (h₁.add h₂)
  let L := DistribMulAction.toLinearEquiv ℝ (Space n)
    (Units.mk0 (Real.sqrt v) (Real.sqrt_pos.mpr hv).ne')
  let f := fun x => f₀ (L.symm x) / |L.toLinearMap.det|
  have hdet := abs_pos.mpr L.isUnit_det'.ne_zero
  have hf' : Measurable f :=
    (hf.comp L.symm.toLinearMap.continuous_of_finiteDimensional.measurable).div_const _
  have hL : Measurable L := L.toLinearMap.continuous_of_finiteDimensional.measurable
  have hnoise : noiseLaw p z t v = ν.map L := rfl
  refine ⟨f, hf',
    fun x => div_pos (hp _) hdet, ?_, ?_, ?_⟩
  · rw [hnoise, hν, densityMeasure_map L _ hf]
  · rw [hnoise]
    apply (integrable_map_measure (g := fun x => -Real.log (f x))
      hf'.log.neg.aestronglyMeasurable hL.aemeasurable).mpr
    change Integrable (fun x => -Real.log (f (L x))) ν
    have he (x : Space n) : -Real.log (f (L x)) = -Real.log (f₀ x) + Real.log |L.toLinearMap.det| := by
      dsimp only [f]
      rw [L.symm_apply_apply, Real.log_div (hp x).ne' hdet.ne']
      ring
    simp_rw [he]
    exact hlog.add (integrable_const _)
  · rw [hnoise, integrable_map_measure (by fun_prop) hL.aemeasurable]
    change Integrable (fun x : Space n => ‖Real.sqrt v • x‖ ^ 2) ν
    simp only [norm_smul, mul_pow]
    exact hsq.const_mul _

/-- Changing the Gaussian reference lowers the divergence. The same
covariance order gives the lower bound on the actual noise entropy. -/
theorem comparison (p : Law ι) (z : ι → Space n) {t v : ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} (hv : 0 < v)
    (hc : (noiseLaw p z t v)[id] = 0)
    (hV : v • 1 ≤ J) (hJ : J ≤ covarianceMatrix (noiseLaw p z t v)) :
    klDiv (noiseLaw p z t v) (multivariateGaussian 0 J) ≠ ∞ ∧
      2 * (klDiv (noiseLaw p z t v) (multivariateGaussian 0 J)).toReal ≤
        2 * (klDiv (Letters.InformationDerivative.output p (Real.sqrt (t / v) • z)) (stdGaussian (Space n))).toReal ∧
      2 * differentialEntropy (multivariateGaussian 0 J) -
        2 * (klDiv (noiseLaw p z t v) (multivariateGaussian 0 J)).toReal ≤
        2 * differentialEntropy (noiseLaw p z t v) := by
  let ρ := noiseLaw p z t v
  let V : Matrix (Fin n) (Fin n) ℝ := v • 1
  let C := covarianceMatrix ρ
  have hVp : V.PosDef := scalar_posDef hv
  have hJp := posDef_of_le hVp hV
  obtain ⟨f, hf, hp, he, hi, hm⟩ := noiseLaw_density p z hv (t := t)
  have he' : ρ = densityMeasure f := he
  let : IsProbabilityMeasure (densityMeasure f) := he' ▸ inferInstance
  have hkl (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosDef) :
      klDiv ρ (multivariateGaussian 0 K) ≠ ∞ ∧
        2 * (klDiv ρ (multivariateGaussian 0 K)).toReal =
          (K⁻¹ * C).trace + (n : ℝ) * Real.log (2 * Real.pi) +
            Real.log K.det - 2 * differentialEntropy ρ := by
    have h := kl_reference hf hp (he' ▸ hi) (he' ▸ hm) hK
    rw [← he', quadratic_moment hm hc] at h
    exact h
  have hklJ := hkl J hJp
  have hklV := hkl V hVp
  have htrace := reference_trace hv hV hJ
  have hE : (n : ℝ) ≤ (J⁻¹ * C).trace := by
    have hinv := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJp.det_pos.ne')
    have hJi : (J⁻¹).PosSemidef := hJp.posSemidef.inv
    have htr := trace_product_nonneg hJi (sub_nonneg.mpr hJ).posSemidef
    rw [mul_sub, trace_sub, hinv, trace_one, Fintype.card_fin] at htr
    linarith
  change _ ∧ 2 * (klDiv ρ (multivariateGaussian 0 J)).toReal ≤ _ ∧
    2 * differentialEntropy (multivariateGaussian 0 J) -
      2 * (klDiv ρ (multivariateGaussian 0 J)).toReal ≤ 2 * differentialEntropy ρ
  refine ⟨hklJ.1, ?_, ?_⟩
  · rw [← noiseLaw_kl_scalar p z hv, hklJ.2, hklV.2]
    change Real.log J.det + (J⁻¹ * C).trace ≤ Real.log V.det + (V⁻¹ * C).trace at htrace
    linarith
  · rw [reference_entropy hJp, hklJ.2]
    linarith

end FiniteLaw

end Capacity.NoiseComparison
