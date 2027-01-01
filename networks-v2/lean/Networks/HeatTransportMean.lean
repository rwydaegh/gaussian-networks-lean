import Letters.Channel
import Letters.ScoreTest

/-! Entropy controls the displacement of the mean from a Gaussian reference. -/

noncomputable section

namespace Networks.HeatTransport

open Letters.Channel Matrix MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix.Norms.L2Operator

/-- The covariance quadratic form is bounded by the Euclidean operator norm. -/
theorem covariance_form_le_opNorm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (v : Space n) :
    v ⬝ᵥ H *ᵥ v ≤ ‖H‖ * ‖v‖ ^ 2 := by
  rw [← inner_toEuclideanCLM]
  calc
    ⟪v, toEuclideanCLM (𝕜 := ℝ) H v⟫ ≤ ‖v‖ * ‖toEuclideanCLM (𝕜 := ℝ) H v‖ :=
      real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖H‖ * ‖v‖) := by
      rw [← l2_opNorm_toEuclideanCLM]
      exact mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℝ) H).le_opNorm _) (norm_nonneg _)
    _ = ‖H‖ * ‖v‖ ^ 2 := by ring

/-- A linear Gaussian test normalized by an upper bound on the covariance. -/
private theorem linear_exp_le_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {m : Space n} {M : ℝ} (v : Space n)
    (hM : v ⬝ᵥ H *ᵥ v ≤ M * ‖v‖ ^ 2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (⟪v, x - m⟫ - M * ‖v‖ ^ 2 / 2))
      ∂multivariateGaussian m H) ≤ 1 := by
  let ν := multivariateGaussian m H
  let L : StrongDual ℝ (Space n) := innerSL ℝ v
  have hvar : Var[L; ν] = v ⬝ᵥ H *ᵥ v := by
    change Var[fun x : Space n => ⟪v, x⟫; ν] = _
    rw [← covarianceBilin_self (x := v) (IsGaussian.memLp_two_id (μ := ν)),
      covarianceBilin_multivariateGaussian hH]
  have huv : 0 ≤ v ⬝ᵥ H *ᵥ v := hvar ▸ variance_nonneg _ _
  have hm : ν[L] = L m := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id]
    exact congrArg L (integral_id_multivariateGaussian (μ := m) (S := H))
  have law : HasLaw L (gaussianReal (L m) ((v ⬝ᵥ H *ᵥ v).toNNReal)) ν := by
    refine ⟨by fun_prop, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, hm, hvar]
  have he := mgf_gaussianReal law 1
  simp only [one_pow, mul_one, Real.coe_toNNReal _ huv] at he
  have hi := mgf_pos_iff.mp (he.symm ▸ Real.exp_pos _ : 0 < mgf L ν 1)
  simp only [mgf, one_mul] at he hi
  have hnorm (x : Space n) : Real.exp (⟪v, x - m⟫ - M * ‖v‖ ^ 2 / 2) =
      Real.exp (L x) / Real.exp (L m + M * ‖v‖ ^ 2 / 2) := by
    rw [← Real.exp_sub, inner_sub_right]
    congr 1
    change ⟪v, x⟫ - ⟪v, m⟫ - _ = ⟪v, x⟫ - (⟪v, m⟫ + _)
    ring
  simp_rw [hnorm]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
    (ae_of_all _ fun _ => by positivity), integral_div, he, ← Real.exp_sub,
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_zero, Real.exp_le_exp]
  linarith

/-- A Gaussian mean bound that also applies to posterior laws with arbitrary densities.
The bound holds in extended reals when the relative entropy is infinite. -/
theorem gaussian_mean_kl_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ v : Space n, v ⬝ᵥ H *ᵥ v ≤ M * ‖v‖ ^ 2)
    (m : Space n) (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    (hi : Integrable (fun x => x) μ) :
    ENNReal.ofReal (‖(∫ x, x ∂μ) - m‖ ^ 2 / (2 * M)) ≤
      klDiv μ (multivariateGaussian m H) := by
  let a := (∫ x, x ∂μ) - m
  let v := M⁻¹ • a
  have hi' : Integrable (fun x => ⟪v, x - m⟫) μ := (hi.sub (integrable_const m)).const_inner v
  have ht := Letters.ScoreTest.entropy_test (P := μ) (Q := multivariateGaussian m H)
    (X := fun x => ⟪v, x - m⟫ - M * ‖v‖ ^ 2 / 2) (by fun_prop)
    (hi'.sub (integrable_const _)) (linear_exp_le_one hH v (hbound v))
  have hsub : Integrable (fun x => x - m) μ := hi.sub (integrable_const m)
  have hmean : (∫ x, ⟪v, x - m⟫ ∂μ) = ⟪v, a⟫ := by
    rw [integral_inner hsub, integral_sub hi (integrable_const m),
      integral_const, probReal_univ, one_smul]
  rw [integral_sub hi' (integrable_const _), integral_const, probReal_univ, one_smul, hmean] at ht
  change ENNReal.ofReal (⟪v, a⟫ - M * ‖v‖ ^ 2 / 2) ≤ _ at ht
  have hv : ⟪v, a⟫ - M * ‖v‖ ^ 2 / 2 = ‖a‖ ^ 2 / (2 * M) := by
    simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
    field_simp
    ring
  rwa [hv] at ht

/-- Real-valued Gaussian mean estimate when the relative entropy is finite. -/
theorem gaussian_mean_sq_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ v : Space n, v ⬝ᵥ H *ᵥ v ≤ M * ‖v‖ ^ 2)
    (m : Space n) (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    (hi : Integrable (fun x => x) μ) (hk : klDiv μ (multivariateGaussian m H) ≠ ∞) :
    ‖(∫ x, x ∂μ) - m‖ ^ 2 ≤ 2 * M * (klDiv μ (multivariateGaussian m H)).toReal := by
  have hb := (ENNReal.ofReal_le_iff_le_toReal hk).mp (gaussian_mean_kl_le hH hM hbound m μ hi)
  have hh := (div_le_iff₀ (mul_pos (by norm_num) hM)).mp hb
  simpa only [mul_comm (klDiv μ (multivariateGaussian m H)).toReal] using hh

/-- The covariance bound can be specified by its Euclidean operator norm. -/
theorem gaussian_mean_sq_le_of_opNorm_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {M : ℝ} (hM : 0 < M) (hbound : ‖H‖ ≤ M)
    (m : Space n) (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    (hi : Integrable (fun x => x) μ) (hk : klDiv μ (multivariateGaussian m H) ≠ ∞) :
    ‖(∫ x, x ∂μ) - m‖ ^ 2 ≤ 2 * M * (klDiv μ (multivariateGaussian m H)).toReal :=
  gaussian_mean_sq_le hH hM (fun v => (covariance_form_le_opNorm H v).trans
    (mul_le_mul_of_nonneg_right hbound (sq_nonneg _))) m μ hi hk

end Networks.HeatTransport
