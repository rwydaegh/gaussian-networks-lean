import Networks.HeatFaintRegressionGaussian
import Networks.HeatFaintCovariances

/-! The auxiliary Gaussian reference disintegrated with the weak
observation in its first coordinate. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {n : ℕ}

set_option maxHeartbeats 1500000 in
/-- The covariance and mean in the reverse Gaussian regression are the
Schur complement and regression coefficient of the physical reference. -/
theorem faintReference_reverse {R U S : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (hU : U.PosSemidef) (hS : S.PosSemidef)
    (hRS : R = (3 : ℝ) • 1 + S) {s : ℝ} (hs : 0 ≤ s) (hs3 : 3 * s ≤ 1)
    (hK : (faintReverseCovariance R U (1 + s • S) s).PosDef) :
    let ν₀ := (multivariateGaussian (0 : Space n) R).prod (multivariateGaussian 0 U)
    let νz := multivariateGaussian (0 : Space n) ((1 - 3 * s) • 1)
    let V := 1 + s • S
    (ν₀.prod νz).map (fun p => (Real.sqrt s • p.1.1 + p.2, p.1.1 + p.1.2)) =
      (multivariateGaussian 0 V) ⊗ₘ gaussianAffineKernel
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((Real.sqrt s • R) * V⁻¹))
        (faintReverseCovariance R U V s) := by
  intro ν₀ νz V
  let μ := ν₀.prod νz
  let Ξ := (Space n × Space n) × Space n
  let b : Ξ → Space n := fun p => p.1.1
  let w : Ξ → Space n := fun p => p.1.2
  let z : Ξ → Space n := Prod.snd
  let x : Ξ → Space n := fun p => Real.sqrt s • b p + z p
  let y : Ξ → Space n := fun p => b p + w p
  have hb : Measurable b := by unfold b; fun_prop
  have hw : Measurable w := by unfold w; fun_prop
  have hz : Measurable z := measurable_snd
  have hx : Measurable x := (hb.const_smul (Real.sqrt s)).add hz
  have hy : Measurable y := hb.add hw
  have hbL : HasLaw b (multivariateGaussian 0 R) μ := by
    refine ⟨hb.aemeasurable, ?_⟩
    change μ.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst]
    simp [μ, ν₀, Measure.map_fst_prod]
  have hwL : HasLaw w (multivariateGaussian 0 U) μ := by
    refine ⟨hw.aemeasurable, ?_⟩
    change μ.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst]
    simp [μ, ν₀, Measure.map_fst_prod, Measure.map_snd_prod]
  have hzL : HasLaw z νz μ := by
    refine ⟨hz.aemeasurable, ?_⟩
    exact measurePreserving_snd.map_eq
  have hbz : IndepFun b z μ := indepFun_prod measurable_fst measurable_id
  have hyz : IndepFun y z μ :=
    indepFun_prod (measurable_fst.add measurable_snd :
      Measurable (fun p : Space n × Space n => p.1 + p.2)) measurable_id
  have hbwz : IndepFun (fun ω => (b ω, w ω)) z μ := indepFun_prod measurable_id measurable_id
  have hbw : IndepFun b w μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hb.aemeasurable hw.aemeasurable,
      hbL.map_eq, hwL.map_eq]
    change μ.map Prod.fst = ν₀
    simp [μ, Measure.map_fst_prod]
  have hV : V.PosDef := PosDef.one.add_posSemidef (hS.smul hs)
  have hzP := (Matrix.PosSemidef.one (n := Fin n) (R := ℝ)).smul (sub_nonneg.mpr hs3)
  have hX : HasLaw x (multivariateGaussian 0 V) μ := by
    have h := hasLaw_linear_multivariateGaussian hR hzP hbL hzL hbz (Real.sqrt s) 1
    have hcov : s • R + (1 - 3 * s) • 1 = V := by
      rw [hRS, smul_add, smul_smul]
      dsimp [V]
      module
    simpa only [Real.sq_sqrt hs, one_pow, one_smul, smul_zero, add_zero, hcov, x] using h
  have hY : HasLaw y (multivariateGaussian 0 (R + U)) μ := by
    have h := hasLaw_linear_multivariateGaussian hR hU hbL hwL hbw 1 1
    simpa only [one_pow, one_smul, add_zero, y] using h
  have hmean : ∫ ω, y ω ∂μ = 0 := by
    rw [hY.integral_eq, integral_id_multivariateGaussian]
  have hcross (i j : Fin n) :
      cov[(fun ω => y ω i), (fun ω => x ω j); μ] = (Real.sqrt s • R) i j := by
    have hyi : MemLp (fun ω => y ω i) 2 μ :=
      (hY.hasGaussianLaw.map_fun (EuclideanSpace.proj i)).memLp_two
    have hbj : MemLp (fun ω => b ω j) 2 μ :=
      (hbL.hasGaussianLaw.map_fun (EuclideanSpace.proj j)).memLp_two
    have hzj : MemLp (fun ω => z ω j) 2 μ :=
      (hzL.hasGaussianLaw.map_fun (EuclideanSpace.proj j)).memLp_two
    have h0 := (hyz.comp (φ := fun v : Space n => v i) (ψ := fun v : Space n => v j)
      (by fun_prop) (by fun_prop)).covariance_eq_zero hyi hzj
    have hc := covariance_linear_pair hbL.hasGaussianLaw hwL.hasGaussianLaw hbw
      1 1 1 0 i j
    simp only [one_smul, zero_smul, add_zero, one_mul, mul_zero, zero_mul,
      covariance_eval_hasLaw_gaussian hR hbL] at hc
    change cov[(fun ω => y ω i), (fun ω => z ω j); μ] = 0 at h0
    change cov[(fun ω => y ω i), (fun ω => Real.sqrt s * b ω j) + (fun ω => z ω j); μ] =
      Real.sqrt s * R i j
    rw [covariance_add_right hyi (hbj.const_mul _) hzj, covariance_const_mul_right, h0, add_zero]
    rw [show cov[(fun ω => y ω i), (fun ω => b ω j); μ] = R i j from hc]
  let F : Ξ →L[ℝ] (Space n × Space n) := ContinuousLinearMap.fst ℝ _ _
  let Z : Ξ →L[ℝ] Space n := ContinuousLinearMap.snd ℝ _ _
  let B : Ξ →L[ℝ] Space n := (ContinuousLinearMap.fst ℝ _ _).comp F
  let W : Ξ →L[ℝ] Space n := (ContinuousLinearMap.snd ℝ _ _).comp F
  have hg := hbwz.hasGaussianLaw (hbw.hasGaussianLaw hbL.hasGaussianLaw hwL.hasGaussianLaw)
    hzL.hasGaussianLaw
  have hxy : HasGaussianLaw (fun ω => (x ω, y ω)) μ :=
    hg.map_fun ((Real.sqrt s • B + Z).prod (B + W))
  rw [← faintReverseCovariance_eq_schur hR.isHermitian hs] at hK ⊢
  exact gaussianPair_compProd_of_covariances hx hy hxy hV hX hmean
    (covariance_eval_hasLaw_gaussian (hR.add hU) hY) hcross hK

end Networks.Heat
