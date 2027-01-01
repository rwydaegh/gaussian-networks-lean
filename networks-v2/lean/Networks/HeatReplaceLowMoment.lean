import Networks.HeatReplaceHighFinal
import Networks.HeatReplaceLinearMoment
import Networks.HeatReplaceResampleKernel

/-! Second moments of the averaged low coefficient in the replacement proof. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Letters.Channel Matrix Heat.Resample
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {U A : Type*} [MeasurableSpace U] [MeasurableSpace A]
variable [Fintype A] [MeasurableSingletonClass A] {n m : ℕ}

local notation "E" => Space n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

omit [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] in
theorem norm_averageMatrix_le (hm : 0 < m) (M : A → Mat) {k : ℝ}
    (hM : ∀ a, ‖M a‖ ≤ k) (x : Fin m → A) :
    ‖averageMatrix M x‖ ≤ k := by
  have he : averageMatrix M x = (m : ℝ)⁻¹ • ∑ i, M (x i) := by
    ext i j
    simp [averageMatrix, Heat.Resample.average, Matrix.smul_apply, Matrix.sum_apply]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm'.le)]
  calc
    _ ≤ (m : ℝ)⁻¹ * ∑ i, ‖M (x i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm'.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hM (x i)) (inv_nonneg.mpr hm'.le)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hm'.ne', one_mul]

private theorem norm_matrix_apply_le (M : Mat) (y : E) :
    ‖M.toEuclideanLin y‖ ≤ ‖M‖ * ‖y‖ := by
  exact M.l2_opNorm_mulVec y

open scoped Classical in
theorem memLp_finiteMatrix_apply {μ : Measure U} (B : A → Mat) {a : U → A} {G : U → E}
    (ha : Measurable a) (hG : Measurable G) (hG₂ : MemLp G 2 μ) {k : ℝ}
    (hB : ∀ a, ‖B a‖ ≤ k) :
    MemLp (fun u => (B (a u)).toEuclideanLin (G u)) 2 μ := by
  apply hG₂.of_le_mul (c := k) (measurable_projected B ha hG).aestronglyMeasurable
  exact ae_of_all _ fun u => (norm_matrix_apply_le (B (a u)) (G u)).trans
    (mul_le_mul_of_nonneg_right (hB (a u)) (norm_nonneg _))

/-- The expected energy of a finite family of coefficients applied to
independent Gaussian noise is bounded by the covariance cap times their
mean squared Frobenius norm. -/
theorem secondMoment_finiteMatrix_gaussian_le {μ : Measure U} [IsProbabilityMeasure μ]
    (B : A → Mat) {a : U → A} {G' : U → E} (ha : Measurable a) (hG' : Measurable G')
    {R : Mat} (hR : R.PosSemidef) {c : ℝ} (hc : (c • 1 - R).PosSemidef)
    (hprod : μ.map (fun u => (a u, G' u)) = (μ.map a).prod (multivariateGaussian 0 R))
    {k : ℝ} (hB : ∀ a, ‖B a‖ ≤ k) :
    secondMoment μ (fun u => (B (a u)).toEuclideanLin (G' u)) ≤
      c * ∫ u, froSq (B (a u)) ∂μ := by
  let ρ := multivariateGaussian (0 : E) R
  have h₂ : MemLp (fun z : A × E => z.2) 2 ((μ.map a).prod ρ) :=
    (IsGaussian.memLp_two_id (μ := ρ)).comp_snd (μ.map a)
  have hB₂ := memLp_finiteMatrix_apply B measurable_fst measurable_snd h₂ hB
  have hm := measurable_projected B (Ω := A × E) measurable_fst measurable_snd
  unfold secondMoment
  have h := integral_map (ha.prodMk hG').aemeasurable (hm.norm.pow_const 2).aestronglyMeasurable
    (μ := μ)
  rw [hprod] at h
  rw [← h, integral_prod _ ((memLp_two_iff_integrable_sq_norm hB₂.aestronglyMeasurable).mp hB₂)]
  rw [← integral_map ha.aemeasurable (measurable_of_finite (fun a => froSq (B a))).aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro b
  exact gaussian_linear_secondMoment_le (B b) hR hc

/-- Separate the Gaussian energy from the coupling error. The operator bound
controls the difference even when the old noise depends on the labels. -/
theorem secondMoment_finiteMatrix_le_of_coupling {μ : Measure U} [IsProbabilityMeasure μ]
    (B : A → Mat) {a : U → A} {G G' : U → E} (ha : Measurable a)
    (hG : Measurable G) (hG' : Measurable G') (hG₂ : MemLp G 2 μ)
    {R : Mat} (hR : R.PosSemidef) {c k : ℝ} (hc : (c • 1 - R).PosSemidef)
    (hk : 0 ≤ k) (hB : ∀ a, ‖B a‖ ≤ k)
    (hprod : μ.map (fun u => (a u, G' u)) = (μ.map a).prod (multivariateGaussian 0 R)) :
    secondMoment μ (fun u => (B (a u)).toEuclideanLin (G u)) ≤
      2 * c * (∫ u, froSq (B (a u)) ∂μ) +
        2 * k ^ 2 * secondMoment μ (fun u => G u - G' u) := by
  let Q : U → E →L[ℝ] E := fun u => (B (a u)).toEuclideanLin.toContinuousLinearMap
  have hGs : μ.map G' = multivariateGaussian (0 : E) R :=
    map_right_of_joint_prod ha hG' hprod
  have hG'₂ : MemLp G' 2 μ :=
    IsGaussian.memLp_two_id.comp_measurePreserving ⟨hG', hGs⟩
  have hD₂ : MemLp (fun u => G u - G' u) 2 μ := hG₂.sub hG'₂
  have hBₘ : AEStronglyMeasurable Q μ :=
    ((measurable_of_finite (fun b => (B b).toEuclideanLin.toContinuousLinearMap)).comp ha).aestronglyMeasurable
  have hQ : ∀ᵐ u ∂μ, ‖Q u‖ ≤ k := by
    refine ae_of_all _ fun u => ?_
    exact ContinuousLinearMap.opNorm_le_bound _ hk fun x =>
      (norm_matrix_apply_le (B (a u)) x).trans
        (mul_le_mul_of_nonneg_right (hB (a u)) (norm_nonneg _))
  have hroot := secondMomentRoot_apply_le hBₘ hk hQ hD₂
  have hG₂B : MemLp (fun u => Q u (G u)) 2 μ :=
    memLp_finiteMatrix_apply B ha hG hG₂ hB
  have hG'₂B : MemLp (fun u => Q u (G' u)) 2 μ :=
    memLp_finiteMatrix_apply B ha hG' hG'₂ hB
  have hD₂B : MemLp (fun u => Q u (G u - G' u)) 2 μ :=
    memLp_finiteMatrix_apply B ha (hG.sub hG') hD₂ hB
  have hG'ᵢ := (memLp_two_iff_integrable_sq_norm hG'₂B.aestronglyMeasurable).mp hG'₂B
  have hDᵢ := (memLp_two_iff_integrable_sq_norm hD₂B.aestronglyMeasurable).mp hD₂B
  have hGᵢ := (memLp_two_iff_integrable_sq_norm hG₂B.aestronglyMeasurable).mp hG₂B
  have htri : secondMoment μ (fun u => Q u (G u)) ≤
      2 * secondMoment μ (fun u => Q u (G' u)) +
        2 * secondMoment μ (fun u => Q u (G u - G' u)) := by
    unfold secondMoment
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hG'ᵢ.const_mul 2) (hDᵢ.const_mul 2)]
    apply integral_mono hGᵢ ((hG'ᵢ.const_mul 2).add (hDᵢ.const_mul 2))
    intro u
    have hu : Q u (G u) = Q u (G' u) + Q u (G u - G' u) := by
      rw [← map_add, add_comm (G' u), sub_add_cancel]
    simp only [Pi.add_apply, hu]
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Q u (G' u)) (Q u (G u - G' u))) 2
    nlinarith only [hn, sq_nonneg (‖Q u (G' u)‖ - ‖Q u (G u - G' u)‖)]
  have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
  unfold secondMomentRoot at hsquare
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hsquare
  have hgauss := secondMoment_finiteMatrix_gaussian_le B ha hG' hR hc hprod hB
  change secondMoment μ (fun u => (B (a u)).toEuclideanLin (G u)) ≤ _ at htri
  change _ ≤ 2 * secondMoment μ (fun u => (B (a u)).toEuclideanLin (G' u)) +
    2 * secondMoment μ (fun u => (B (a u)).toEuclideanLin (G u - G' u)) at htri
  change secondMoment μ (fun u => (B (a u)).toEuclideanLin (G u - G' u)) ≤
    k ^ 2 * secondMoment μ (fun u => G u - G' u) at hsquare
  linarith only [htri, hsquare, hgauss]

theorem abs_integral_finiteMatrix_inner_le {μ : Measure U} (B : A → Mat) {a : U → A}
    {δ G : U → E} (ha : Measurable a) (hG : Measurable G) (hG₂ : MemLp G 2 μ)
    (hδ : MemLp δ 2 μ) {k : ℝ} (hB : ∀ a, ‖B a‖ ≤ k) :
    |∫ u, ⟪δ u, (B (a u)).toEuclideanLin (G u)⟫_ℝ ∂μ| ≤
      Real.sqrt (secondMoment μ δ) *
        Real.sqrt (secondMoment μ (fun u => (B (a u)).toEuclideanLin (G u))) :=
  abs_integral_inner_le_secondMomentRoot hδ (memLp_finiteMatrix_apply B ha hG hG₂ hB)

end Networks.HeatReplace
