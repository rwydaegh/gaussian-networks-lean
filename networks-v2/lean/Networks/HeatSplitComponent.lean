import Networks.HeatFaintRegressionGaussian

/-! A weak observation and the ordinary sum share the variance-three
noise block. Regression gives their joint Gaussian law at each input. -/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory ProbabilityTheory Letters.Channel

variable {n : ℕ}

private abbrev centered (v : ℝ) : Measure (Space n) :=
  multivariateGaussian 0 (v • (1 : Matrix (Fin n) (Fin n) ℝ))

private theorem regress_pair {s : ℝ} (hs : 0 ≤ s) (hs3 : 3 * s ≤ 1) :
    MeasurePreserving (fun z : Space n × Space n =>
      (Real.sqrt s • z.1 + z.2, (1 - 3 * s) • z.1 - (3 * Real.sqrt s) • z.2))
      ((centered 3).prod (centered (1 - 3 * s)))
      ((multivariateGaussian 0 1).prod (centered (3 * (1 - 3 * s)))) := by
  let μ : Measure (Space n × Space n) := (centered 3).prod (centered (1 - 3 * s))
  have hU : HasLaw Prod.fst (centered 3) μ := measurePreserving_fst.hasLaw
  have hV : HasLaw Prod.snd (centered (1 - 3 * s)) μ := measurePreserving_snd.hasLaw
  have hi : IndepFun Prod.fst Prod.snd μ := indepFun_prod measurable_id measurable_id
  obtain ⟨hW, hR⟩ := faintNoise_marginal_laws hs hs3 hU hV hi
  have h := (faintNoise_residual_independent hs3 hU hV hi).map_prod_eq_prod_map_map
    hW.aemeasurable hR.aemeasurable
  rw [hW.map_eq, hR.map_eq] at h
  exact ⟨by fun_prop, h⟩

private theorem residual_sum {v : ℝ} (hv : 0 ≤ v) :
    MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
      ((centered v).prod (multivariateGaussian 0 1)) (centered (1 + v)) := by
  let μ : Measure (Space n × Space n) := (centered v).prod (multivariateGaussian 0 1)
  have hU : HasLaw Prod.fst (centered v) μ := measurePreserving_fst.hasLaw
  have hV : HasLaw Prod.snd (multivariateGaussian 0 1) μ := measurePreserving_snd.hasLaw
  have hi : IndepFun Prod.fst Prod.snd μ := indepFun_prod measurable_id measurable_id
  have h := hasLaw_linear_multivariateGaussian (Matrix.PosSemidef.one.smul hv)
    Matrix.PosSemidef.one hU hV hi 1 1
  have he : v • (1 : Matrix (Fin n) (Fin n) ℝ) + 1 =
      (1 + v) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [add_smul, one_smul, add_comm]
  refine ⟨by fun_prop, ?_⟩
  simpa only [one_smul, one_pow, add_zero, he] using h.map_eq

/-- Regress the shared Gaussian block, then add the independent unit
noise to its residual. The endpoint with zero auxiliary noise is allowed. -/
private theorem regress_three {s : ℝ} (hs : 0 ≤ s) (hs3 : 3 * s ≤ 1) (b : Space n) :
    MeasurePreserving (fun p : (Space n × Space n) × Space n =>
      (b + (Real.sqrt s • p.1.2 + p.2),
        ((1 - 3 * s) • p.1.2 - (3 * Real.sqrt s) • p.2) + p.1.1))
      ((((stdGaussian (Space n)).prod (centered 3))).prod (centered (1 - 3 * s)))
      ((multivariateGaussian b 1).prod (centered (1 + 3 * (1 - 3 * s)))) := by
  let G := multivariateGaussian (0 : Space n) 1
  let U : Measure (Space n) := centered 3
  let V : Measure (Space n) := centered (1 - 3 * s)
  let R : Measure (Space n) := centered (3 * (1 - 3 * s))
  have h₁ := Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc G U V)
  have h₂ := ((regress_pair (n := n) hs hs3).prod (MeasurePreserving.id G)).comp h₁
  have h₃ := (measurePreserving_prodAssoc G R G).comp h₂
  have hshift : MeasurePreserving (fun x => b + x) G (multivariateGaussian b 1) :=
    ⟨by fun_prop, map_add_multivariateGaussian_zero 1 b⟩
  have hv : 0 ≤ 3 * (1 - 3 * s) := by linarith
  rw [← multivariateGaussian_zero_one]
  exact (hshift.prod (residual_sum hv)).comp h₃

/-- The actual observation obtained from three independent noises has
the conditional Gaussian law at each fixed input pair. -/
theorem component {Ω : Type} (A B : Ω → Space n) {s : ℝ} (hs : 0 ≤ s)
    (hs3 : 3 * s ≤ 1) (ω : Ω) :
    (((stdGaussian (Space n)).prod (multivariateGaussian (0 : Space n) ((3 : ℝ) • 1))).prod
      (multivariateGaussian (0 : Space n) ((1 - 3 * s) • 1))).map
        (fun p => (Real.sqrt s • (B ω + p.1.2) + p.2, B ω + p.1.2 + (A ω + p.1.1))) =
      faintComponentLaw A B s ω := by
  have h := regress_three hs hs3 (Real.sqrt s • B ω)
  rw [faintComponentLaw, ← h.map_eq, Measure.map_map (by unfold faintComponentMean; fun_prop)
    h.measurable]
  refine congrArg (fun f => Measure.map f _) ?_
  funext p
  apply Prod.ext
  · simp only [Function.comp_apply, smul_add, add_assoc]
  · simp only [Function.comp_apply, faintComponentMean, add_sub_cancel_left, smul_add,
      smul_smul, mul_assoc, ← pow_two, Real.sq_sqrt hs, sub_smul, one_smul]
    abel

end Networks.Heat.Split
