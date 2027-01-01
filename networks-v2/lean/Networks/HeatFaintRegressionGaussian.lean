import Networks.HeatFaintRegression

/-! Gaussian regression and physical joint laws for the two weak-observation formulas. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory ProbabilityTheory
open Capacity.NoiseComparison (densityMeasure)
open scoped BigOperators ENNReal

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- A Gaussian kernel whose mean is a measurable function of the input. -/
def gaussianAffineKernel (m : Space n → Space n) (H : Matrix (Fin n) (Fin n) ℝ) :
    Kernel (Space n) (Space n) :=
  (Kernel.const (Space n) (volume : Measure (Space n))).withDensity
    fun x y => ENNReal.ofReal (gaussianDensity H (y - m x))

private theorem affineGaussianDensity_measurable {m : Space n → Space n} (hm : Measurable m)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (Function.uncurry (fun x y => ENNReal.ofReal (gaussianDensity H (y - m x)))) :=
  ((contDiff_gaussianDensity H 0).continuous.measurable.comp
    (measurable_snd.sub (hm.comp measurable_fst))).ennreal_ofReal

theorem gaussianAffineKernel_apply {m : Space n → Space n} (hm : Measurable m)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (x : Space n) :
    gaussianAffineKernel m H x = multivariateGaussian (m x) H := by
  unfold gaussianAffineKernel
  rw [Kernel.withDensity_apply _ (affineGaussianDensity_measurable hm H)]
  exact gaussianDensity_measure _ hH

theorem isMarkovKernel_gaussianAffineKernel {m : Space n → Space n} (hm : Measurable m)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    IsMarkovKernel (gaussianAffineKernel m H) := by
  refine ⟨fun x => ?_⟩
  rw [gaussianAffineKernel_apply hm hH]
  infer_instance

/-- The joint law of a Gaussian observation and a Gaussian residual shifted
by a measurable function of that observation, in conditional-kernel form. -/
theorem gaussianAffinePair_compProd {H K : Matrix (Fin n) (Fin n) ℝ}
    (_hH : H.PosDef) (hK : K.PosDef) (a : Space n) {m : Space n → Space n} (hm : Measurable m) :
    ((multivariateGaussian a H).prod (multivariateGaussian 0 K)).map
      (fun z : Space n × Space n => (z.1, m z.1 + z.2)) =
        (multivariateGaussian a H) ⊗ₘ gaussianAffineKernel m K := by
  have := isMarkovKernel_gaussianAffineKernel hm hK
  let Q : Space n × Space n → Space n × Space n := fun z => (z.1, m z.1 + z.2)
  have hQ : Measurable Q := measurable_fst.prodMk ((hm.comp measurable_fst).add measurable_snd)
  ext q hq
  change (((multivariateGaussian a H).prod (multivariateGaussian 0 K)).map Q) q = _
  rw [Measure.map_apply hQ hq, Measure.prod_apply (hQ hq), Measure.compProd_apply hq]
  refine lintegral_congr fun x => ?_
  rw [gaussianAffineKernel_apply hm hK, ← map_add_multivariateGaussian_zero K (m x)]
  exact (Measure.map_apply (f := fun z : Space n => m x + z)
    (measurable_const.add measurable_id) (measurable_prodMk_left hq)).symm

/-- A translated conditional Gaussian and its Gaussian first coordinate have
the product of their two densities on the product space. -/
theorem gaussianAffinePair_density {H K : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (hK : K.PosDef) (a : Space n) {m : Space n → Space n} (hm : Measurable m) :
    ((multivariateGaussian a H).prod (multivariateGaussian 0 K)).map
      (fun z : Space n × Space n => (z.1, m z.1 + z.2)) =
        volume.withDensity (fun z => ENNReal.ofReal
          (gaussianDensity H (z.1 - a) * gaussianDensity K (z.2 - m z.1))) := by
  have h := isMarkovKernel_gaussianAffineKernel hm hK
  change IsMarkovKernel ((Kernel.const (Space n) (volume : Measure (Space n))).withDensity
      fun x y => ENNReal.ofReal (gaussianDensity K (y - m x))) at h
  have hmarg : Measurable (fun x : Space n => ENNReal.ofReal (gaussianDensity H (x - a))) :=
    ((contDiff_gaussianDensity H 0).continuous.measurable.comp (measurable_id.sub_const a)).ennreal_ofReal
  rw [gaussianAffinePair_compProd hH hK a hm]
  conv_lhs => lhs; rw [← gaussianDensity_measure a hH]
  unfold gaussianAffineKernel
  rw [Measure.withDensity_compProd_withDensity hmarg (affineGaussianDensity_measurable hm K),
    Measure.compProd_const, ← Measure.volume_eq_prod]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (gaussianDensity_pos hH _).le).symm

/-- The two physical observations at a fixed input word, written with the
independent standard noise and the independent residual noise. -/
def faintComponentLaw (A B : Ω → Space n) (s : ℝ) (ω : Ω) :
    Measure (Space n × Space n) :=
  ((multivariateGaussian (Real.sqrt s • B ω) 1).prod
    (multivariateGaussian 0 ((1 + 3 * (1 - 3 * s)) • (1 : Matrix (Fin n) (Fin n) ℝ)))).map
      (fun z => (z.1, faintComponentMean A B s z.1 ω + z.2))

/-- The finite weighted sum of the physical component laws gives the joint
law that admits the reverse disintegration. -/
theorem faintJointDensity_measure_eq_sum {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (A B : Ω → Space n) {s : ℝ} (hs3 : 3 * s ≤ 1) :
    volume.withDensity (fun z => ENNReal.ofReal (faintJointDensity p A B s z)) =
      ∑ ω, ENNReal.ofReal (p ω) • faintComponentLaw A B s ω := by
  let K := (1 + 3 * (1 - 3 * s)) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hK : K.PosDef := Matrix.PosDef.one.smul (by linarith)
  let d : Ω → Space n × Space n → ℝ := fun ω z =>
    gaussianDensity 1 (z.1 - Real.sqrt s • B ω) *
      gaussianDensity K (z.2 - faintComponentMean A B s z.1 ω)
  have hd (ω : Ω) : Measurable (fun z => ENNReal.ofReal (d ω z)) := by
    have hG (H : Matrix (Fin n) (Fin n) ℝ) : Measurable (gaussianDensity H) :=
      (contDiff_gaussianDensity H 0).continuous.measurable
    unfold d faintComponentMean
    fun_prop
  have hlaw (ω : Ω) : faintComponentLaw A B s ω =
      volume.withDensity (fun z => ENNReal.ofReal (d ω z)) := by
    exact gaussianAffinePair_density Matrix.PosDef.one hK (Real.sqrt s • B ω)
      (m := fun x => faintComponentMean A B s x ω) (by unfold faintComponentMean; fun_prop)
  have hdnonneg (ω : Ω) (z : Space n × Space n) : 0 ≤ d ω z :=
    mul_nonneg (gaussianDensity_pos Matrix.PosDef.one _).le (gaussianDensity_pos hK _).le
  have hden (z : Space n × Space n) : ENNReal.ofReal (faintJointDensity p A B s z) =
      ∑ ω, ENNReal.ofReal (p ω) * ENNReal.ofReal (d ω z) := by
    unfold faintJointDensity
    simp only [mul_assoc, ← ENNReal.ofReal_mul (hp _), ← ENNReal.ofReal_sum_of_nonneg
      (fun ω _ => mul_nonneg (hp ω) (hdnonneg ω z))]
    rfl
  ext q hq
  rw [withDensity_apply _ hq, ← Measure.sum_fintype, Measure.sum_apply _ hq, tsum_fintype]
  simp_rw [hden, hlaw]
  rw [lintegral_finsetSum _ (f := fun ω z => ENNReal.ofReal (p ω) * ENNReal.ofReal (d ω z))
    (fun ω _ => measurable_const.mul (hd ω))]
  exact Finset.sum_congr rfl fun ω _ => by
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hq, lintegral_const_mul _ (hd ω)]

/-- The reverse conditional decomposition written directly for the finite
mixture of the physical component laws. -/
theorem faintComponentLaw_sum_eq_compProd {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (A B : Ω → Space n) {s : ℝ} (hs3 : 3 * s ≤ 1) :
    (∑ ω, ENNReal.ofReal (p ω) • faintComponentLaw A B s ω) =
      (densityMeasure (mixtureDensity p (fun ω => Real.sqrt s • B ω) 1)) ⊗ₘ
        faintAuxKernel p A B s := by
  rw [← faintJointDensity_measure_eq_sum hp A B hs3,
    faintJointDensity_measure_eq_compProd hp hp1 A B hs3]

section GaussianConditioning

variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
variable {X Y : Ξ → Space n}

omit [IsProbabilityMeasure μ] in
private theorem gaussian_indep_of_covariance_eval
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) μ)
    (hc : ∀ i j, cov[(fun ω => X ω i), (fun ω => Y ω j); μ] = 0) :
    IndepFun X Y μ := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  exact ((hXY.map_equiv_fun (E.prodCongr E)).indepFun_of_covariance_eval hc).comp
    E.symm.continuous.measurable E.symm.continuous.measurable

private theorem covariance_matrix_left (M : Matrix (Fin n) (Fin n) ℝ)
    (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y μ) (i j : Fin n) :
    cov[(fun ω => ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (X ω)) i), (fun ω => Y ω j); μ] =
      (M * Matrix.of (fun i j => cov[(fun ω => X ω i), (fun ω => Y ω j); μ])) i j := by
  change cov[(fun ω => ∑ k, M i k * X ω k), (fun ω => Y ω j); μ] = _
  rw [covariance_fun_sum_left]
  · simp only [covariance_const_mul_left, Matrix.mul_apply, Matrix.of_apply]
  · exact fun k => ((hX.map_fun (EuclideanSpace.proj k)).memLp_two).const_mul _
  · exact (hY.map_fun (EuclideanSpace.proj j)).memLp_two

set_option maxHeartbeats 1000000 in
/-- A centered jointly Gaussian pair admits a Gaussian conditional kernel.
The conditional covariance is the Schur complement and the conditional
mean is the cross-covariance times the marginal precision. -/
theorem gaussianPair_compProd_of_covariances (hX : Measurable X) (hY : Measurable Y)
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) μ)
    {H T R : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hXL : HasLaw X (multivariateGaussian 0 H) μ) (hYm : ∫ ω, Y ω ∂μ = 0)
    (hT : ∀ i j, cov[(fun ω => Y ω i), (fun ω => Y ω j); μ] = T i j)
    (hR : ∀ i j, cov[(fun ω => Y ω i), (fun ω => X ω j); μ] = R i j)
    (hK : (T - R * H⁻¹ * Rᵀ).PosDef) :
    μ.map (fun ω => (X ω, Y ω)) =
      (multivariateGaussian 0 H) ⊗ₘ gaussianAffineKernel (Matrix.toEuclideanCLM (𝕜 := ℝ) (R * H⁻¹))
        (T - R * H⁻¹ * Rᵀ) := by
  let M := R * H⁻¹
  let F : Ξ → Space n := fun ω => Y ω - (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (X ω)
  let L := ContinuousLinearMap.fst ℝ (Space n) (Space n)
  let N := ContinuousLinearMap.snd ℝ (Space n) (Space n)
  have hFG : HasGaussianLaw (fun ω => (X ω, F ω)) μ :=
    hXY.map_fun (L.prod (N - (Matrix.toEuclideanCLM (𝕜 := ℝ) M).comp L))
  have hMx := hXY.fst.map_fun (Matrix.toEuclideanCLM (𝕜 := ℝ) M)
  have hFM : Measurable F := hY.sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable.comp hX)
  have hHcov (i j : Fin n) := covariance_eval_hasLaw_gaussian hH.posSemidef hXL i j
  have hMH : M * H = R := by
    change (R * H⁻¹) * H = R
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit), Matrix.mul_one]
  have hcM (i j : Fin n) : cov[(fun ω => ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (X ω)) i), (fun ω => X ω j); μ] = R i j := by
    rw [covariance_matrix_left M hXY.fst hXY.fst]
    simp_rw [hHcov]
    exact congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hMH
  have hFR (i j : Fin n) : cov[(fun ω => F ω i), (fun ω => X ω j); μ] = 0 := by
    change cov[(fun ω => Y ω i - ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (X ω)) i), (fun ω => X ω j); μ] = _
    have h₁ : MemLp (fun ω => Y ω i) 2 μ := (hXY.snd.map_fun (EuclideanSpace.proj i)).memLp_two
    have h₂ : MemLp (fun ω => ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (X ω)) i) 2 μ :=
      (hMx.map_fun (EuclideanSpace.proj i)).memLp_two
    have h₃ : MemLp (fun ω => X ω j) 2 μ := (hXY.fst.map_fun (EuclideanSpace.proj j)).memLp_two
    rw [covariance_fun_sub_left h₁ h₂ h₃, hR, hcM, sub_self]
  have hIF : IndepFun X F μ := gaussian_indep_of_covariance_eval hFG fun i j => by
    rw [covariance_comm, hFR]
  have hFY (i j : Fin n) :
      cov[(fun ω => F ω i), (fun ω => Y ω j); μ] = (T - M * Rᵀ) i j := by
    change cov[(fun ω => Y ω i - ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (X ω)) i), (fun ω => Y ω j); μ] = _
    have h₁ : MemLp (fun ω => Y ω i) 2 μ := (hXY.snd.map_fun (EuclideanSpace.proj i)).memLp_two
    have h₂ : MemLp (fun ω => ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (X ω)) i) 2 μ :=
      (hMx.map_fun (EuclideanSpace.proj i)).memLp_two
    have h₃ : MemLp (fun ω => Y ω j) 2 μ := (hXY.snd.map_fun (EuclideanSpace.proj j)).memLp_two
    rw [covariance_fun_sub_left h₁ h₂ h₃, hT, covariance_matrix_left M hXY.fst hXY.snd]
    simp_rw [covariance_comm (fun ω => X ω _) (fun ω => Y ω _), hR]
    rfl
  have hFMzero (i j : Fin n) :
      cov[(fun ω => F ω i), (fun ω => ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (X ω)) j); μ] = 0 := by
    exact (hIF.symm.comp (φ := fun x : Space n => x i)
      (ψ := fun x : Space n => ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) x) j) (by fun_prop) (by fun_prop)).covariance_eq_zero
        (hFG.snd.map_fun (EuclideanSpace.proj i)).memLp_two (hMx.map_fun (EuclideanSpace.proj j)).memLp_two
  have hFm : ∫ ω, F ω ∂μ = 0 := by
    unfold F
    rw [integral_sub hXY.snd.integrable hMx.integrable, hYm,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).integral_comp_comm hXY.fst.integrable, hXL.integral_eq,
      integral_id_multivariateGaussian, map_zero, sub_zero]
  have hFL : HasLaw F (multivariateGaussian 0 (T - M * Rᵀ)) μ := by
    apply hasLaw_multivariateGaussian_of_moments hK.posSemidef hFG.snd hFm
    intro i j
    change cov[(fun ω => F ω i), (fun ω => Y ω j - ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (X ω)) j); μ] = _
    have h₁ : MemLp (fun ω => F ω i) 2 μ := (hFG.snd.map_fun (EuclideanSpace.proj i)).memLp_two
    have h₂ : MemLp (fun ω => Y ω j) 2 μ := (hXY.snd.map_fun (EuclideanSpace.proj j)).memLp_two
    have h₃ : MemLp (fun ω => ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (X ω)) j) 2 μ :=
      (hMx.map_fun (EuclideanSpace.proj j)).memLp_two
    rw [covariance_fun_sub_right h₁ h₂ h₃, hFY, hFMzero, sub_zero]
  let Q : Space n × Space n → Space n × Space n := fun z => (z.1, (Matrix.toEuclideanCLM (𝕜 := ℝ) M) z.1 + z.2)
  have hQ : Measurable Q := by unfold Q; fun_prop
  have hmap := hIF.map_prod_eq_prod_map_map hX.aemeasurable hFM.aemeasurable
  rw [hXL.map_eq, hFL.map_eq] at hmap
  rw [← gaussianAffinePair_compProd hH hK 0 (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable]
  change μ.map (fun ω => (X ω, Y ω)) = (((multivariateGaussian 0 H).prod
    (multivariateGaussian 0 (T - M * Rᵀ))).map Q)
  rw [← hmap, Measure.map_map hQ (hX.prodMk hFM)]
  congr 1
  funext ω
  simp [Q, F]

end GaussianConditioning

end Networks.Heat
