import Mathlib.MeasureTheory.Function.L2Space

/-! The Cauchy–Schwarz bounds for the high and low parts of the replacement term. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory
open scoped InnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The square root of the uncentered second moment of a vector. -/
def secondMomentRoot (μ : Measure Ω) (X : Ω → E) : ℝ :=
  Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ)

omit [InnerProductSpace ℝ E] in
private theorem integral_norm_mul_integrable {X Y : Ω → E}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω => ‖X ω‖ * ‖Y ω‖) μ :=
  hX.norm.integrable_mul hY.norm

private theorem integrable_inner_of_memLp {X Y : Ω → E}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω => ⟪X ω, Y ω⟫_ℝ) μ :=
  (integral_norm_mul_integrable hX hY).mono
    (hX.aestronglyMeasurable.inner hY.aestronglyMeasurable)
    (ae_of_all _ fun ω =>
      (norm_inner_le_norm (𝕜 := ℝ) (X ω) (Y ω)).trans (le_abs_self _))

/-- Cauchy–Schwarz for random vectors on the same measure space. -/
theorem abs_integral_inner_le_secondMomentRoot {X Y : Ω → E}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ| ≤ secondMomentRoot μ X * secondMomentRoot μ Y := by
  have hX' : MemLp X (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hX
  have hY' : MemLp Y (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hY
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hX' hY'
  calc
    _ = ‖∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖⟪X ω, Y ω⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ := integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) (integral_norm_mul_integrable hX hY)
      (ae_of_all _ fun _ => norm_inner_le_norm _ _)
    _ ≤ _ := by
      simpa only [Real.rpow_two, secondMomentRoot, Real.sqrt_eq_rpow, one_div] using h

variable {B : Ω → E →L[ℝ] E} {K : ℝ}

private theorem memLp_apply_bounded (hB : AEStronglyMeasurable B μ)
    (hK : ∀ᵐ ω ∂μ, ‖B ω‖ ≤ K) {X : Ω → E} (hX : MemLp X 2 μ) :
    MemLp (fun ω => B ω (X ω)) 2 μ := by
  apply hX.of_le_mul (c := K)
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hB.prodMk hX.aestronglyMeasurable)
  · filter_upwards [hK] with ω hω
    exact ((B ω).le_opNorm (X ω)).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

/-- An almost surely bounded random operator controls the second moment
without any independence hypothesis. -/
theorem secondMomentRoot_apply_le (hB : AEStronglyMeasurable B μ)
    (hK₀ : 0 ≤ K) (hK : ∀ᵐ ω ∂μ, ‖B ω‖ ≤ K) {X : Ω → E} (hX : MemLp X 2 μ) :
    secondMomentRoot μ (fun ω => B ω (X ω)) ≤ K * secondMomentRoot μ X := by
  have hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hpoint : ∀ᵐ ω ∂μ, ‖B ω (X ω)‖ ^ 2 ≤ K ^ 2 * ‖X ω‖ ^ 2 := by
    filter_upwards [hK] with ω hω
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((B ω).le_opNorm (X ω)).trans
      (mul_le_mul_of_nonneg_right hω (norm_nonneg _))) 2
  have hBX := memLp_apply_bounded hB hK hX
  have hBi := (memLp_two_iff_integrable_sq_norm hBX.aestronglyMeasurable).mp hBX
  have h := integral_mono_ae hBi (hi.const_mul (K ^ 2)) hpoint
  rw [integral_const_mul] at h
  unfold secondMomentRoot
  exact (Real.sqrt_le_sqrt h).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK₀])

/-- The same sample substitutes `G'` for `G` in both the displacement and the
linear score. The bounds use the second moment of `B G'` and the operator bound
of `B` for the two resulting terms. -/
theorem abs_integral_coupling_change_le (hB : AEStronglyMeasurable B μ)
    (hK₀ : 0 ≤ K) (hK : ∀ᵐ ω ∂μ, ‖B ω‖ ≤ K)
    {δ δ' G G' : Ω → E} (hδ : MemLp δ 2 μ) (hG : MemLp G 2 μ) (hG' : MemLp G' 2 μ)
    (hc : ∀ᵐ ω ∂μ, δ' ω - δ ω = G ω - G' ω) :
    |(∫ ω, ⟪δ' ω, B ω (G' ω)⟫_ℝ ∂μ) - (∫ ω, ⟪δ ω, B ω (G ω)⟫_ℝ ∂μ)| ≤
      secondMomentRoot μ (fun ω => G ω - G' ω) *
        (secondMomentRoot μ (fun ω => B ω (G' ω)) + K * secondMomentRoot μ δ) := by
  let Δ := fun ω => G ω - G' ω
  have hΔ : MemLp Δ 2 μ := hG.sub hG'
  have he : δ' =ᵐ[μ] fun ω => δ ω + Δ ω := by
    filter_upwards [hc] with ω hω
    exact eq_add_of_sub_eq' hω
  have hδ' : MemLp δ' 2 μ := (hδ.add hΔ).ae_eq he.symm
  have hBG := memLp_apply_bounded hB hK hG
  have hBG' := memLp_apply_bounded hB hK hG'
  have hBΔ := memLp_apply_bounded hB hK hΔ
  have hsplit :
      (∫ ω, ⟪δ' ω, B ω (G' ω)⟫_ℝ ∂μ) - (∫ ω, ⟪δ ω, B ω (G ω)⟫_ℝ ∂μ) =
        (∫ ω, ⟪Δ ω, B ω (G' ω)⟫_ℝ ∂μ) - (∫ ω, ⟪δ ω, B ω (Δ ω)⟫_ℝ ∂μ) := by
    rw [← integral_sub (integrable_inner_of_memLp hδ' hBG') (integrable_inner_of_memLp hδ hBG),
      ← integral_sub (integrable_inner_of_memLp hΔ hBG') (integrable_inner_of_memLp hδ hBΔ)]
    apply integral_congr_ae
    filter_upwards [he] with ω hω
    rw [hω, inner_add_left]
    simp only [Δ, map_sub, inner_sub_right]
    ring
  rw [hsplit]
  calc
    _ ≤ |∫ ω, ⟪Δ ω, B ω (G' ω)⟫_ℝ ∂μ| + |∫ ω, ⟪δ ω, B ω (Δ ω)⟫_ℝ ∂μ| :=
      abs_sub _ _
    _ ≤ secondMomentRoot μ Δ * secondMomentRoot μ (fun ω => B ω (G' ω)) +
        secondMomentRoot μ δ * (K * secondMomentRoot μ Δ) :=
      add_le_add (abs_integral_inner_le_secondMomentRoot hΔ hBG') <|
        (abs_integral_inner_le_secondMomentRoot hδ hBΔ).trans
          (mul_le_mul_of_nonneg_left (secondMomentRoot_apply_le hB hK₀ hK hΔ)
            (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- Support of the high coefficient transfers the projection onto the
displacement before applying Cauchy–Schwarz. This applies also to a projection
and coefficient evaluated at an independent copy. -/
theorem abs_integral_projected_inner_le {P : Ω → E →L[ℝ] E} {δ Y : Ω → E}
    (hδ : MemLp (fun ω => P ω (δ ω)) 2 μ) (hY : MemLp Y 2 μ)
    (hP : ∀ᵐ ω ∂μ, ∀ x y, ⟪P ω x, y⟫_ℝ = ⟪x, P ω y⟫_ℝ)
    (hPY : ∀ᵐ ω ∂μ, P ω (Y ω) = Y ω) :
    |∫ ω, ⟪δ ω, Y ω⟫_ℝ ∂μ| ≤
      secondMomentRoot μ (fun ω => P ω (δ ω)) * secondMomentRoot μ Y := by
  have he : (∫ ω, ⟪δ ω, Y ω⟫_ℝ ∂μ) = ∫ ω, ⟪P ω (δ ω), Y ω⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hP, hPY] with ω hω hYω
    rw [hω, hYω]
  rw [he]
  exact abs_integral_inner_le_secondMomentRoot hδ hY

/-- The expected pairing with a mean coefficient can be bounded using the
projected displacement and the coefficient action at an independent label. -/
theorem abs_integral_projected_mean_inner_le {A : Type*} [Fintype A]
    (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (P : A → E →L[ℝ] E)
    {δ : Ω → E} (hδ : MemLp δ 2 μ) (Y : A → Ω → E) (hY : ∀ a, MemLp (Y a) 2 μ)
    (hP : ∀ a x y, ⟪P a x, y⟫_ℝ = ⟪x, P a y⟫_ℝ)
    (hPY : ∀ a, ∀ᵐ ω ∂μ, P a (Y a ω) = Y a ω) :
    |∫ ω, ⟪δ ω, ∑ a, q a • Y a ω⟫_ℝ ∂μ| ≤
      Real.sqrt (∑ a, q a * ∫ ω, ‖P a (δ ω)‖ ^ 2 ∂μ) *
        Real.sqrt (∑ a, q a * ∫ ω, ‖Y a ω‖ ^ 2 ∂μ) := by
  let u := fun a => ∫ ω, ‖P a (δ ω)‖ ^ 2 ∂μ
  let v := fun a => ∫ ω, ‖Y a ω‖ ^ 2 ∂μ
  have hu (a : A) : 0 ≤ u a := integral_nonneg fun _ => sq_nonneg _
  have hv (a : A) : 0 ≤ v a := integral_nonneg fun _ => sq_nonneg _
  have hsingle (a : A) : |∫ ω, ⟪δ ω, Y a ω⟫_ℝ ∂μ| ≤
      Real.sqrt (u a) * Real.sqrt (v a) :=
    abs_integral_projected_inner_le (P := fun _ => P a)
      (hδ.continuousLinearMap_comp (P a)) (hY a) (ae_of_all _ (fun _ => hP a)) (hPY a)
  simp_rw [inner_sum, real_inner_smul_right]
  rw [integral_finsetSum Finset.univ (fun a _ =>
    (integrable_inner_of_memLp hδ (hY a)).const_mul (q a))]
  simp only [integral_const_mul]
  calc
    _ ≤ ∑ a, |q a * ∫ ω, ⟪δ ω, Y a ω⟫_ℝ ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, Real.sqrt (q a * u a) * Real.sqrt (q a * v a) := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, abs_of_nonneg (hq a), Real.sqrt_mul (hq a), Real.sqrt_mul (hq a)]
      calc
        _ ≤ q a * (Real.sqrt (u a) * Real.sqrt (v a)) :=
          mul_le_mul_of_nonneg_left (hsingle a) (hq a)
        _ = (Real.sqrt (q a)) ^ 2 * (Real.sqrt (u a) * Real.sqrt (v a)) := by
          rw [Real.sq_sqrt (hq a)]
        _ = _ := by ring
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun a => mul_nonneg (hq a) (hu a))
      (fun a => mul_nonneg (hq a) (hv a))

/-- The two projected Cauchy–Schwarz bounds for a high coefficient minus its
mean. The weighted second moments are those of the independent-copy term. -/
theorem abs_integral_projected_sub_mean_le {A : Type*} [Fintype A]
    {δ Y : Ω → E} (hδ : MemLp δ 2 μ) (hY : MemLp Y 2 μ)
    {P : Ω → E →L[ℝ] E} (hPδ : MemLp (fun ω => P ω (δ ω)) 2 μ)
    (hP : ∀ᵐ ω ∂μ, ∀ x y, ⟪P ω x, y⟫_ℝ = ⟪x, P ω y⟫_ℝ)
    (hPY : ∀ᵐ ω ∂μ, P ω (Y ω) = Y ω)
    (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (Q : A → E →L[ℝ] E)
    (Z : A → Ω → E) (hZ : ∀ a, MemLp (Z a) 2 μ)
    (hQ : ∀ a x y, ⟪Q a x, y⟫_ℝ = ⟪x, Q a y⟫_ℝ)
    (hQZ : ∀ a, ∀ᵐ ω ∂μ, Q a (Z a ω) = Z a ω) :
    |∫ ω, ⟪δ ω, Y ω - ∑ a, q a • Z a ω⟫_ℝ ∂μ| ≤
      secondMomentRoot μ (fun ω => P ω (δ ω)) * secondMomentRoot μ Y +
        Real.sqrt (∑ a, q a * ∫ ω, ‖Q a (δ ω)‖ ^ 2 ∂μ) *
          Real.sqrt (∑ a, q a * ∫ ω, ‖Z a ω‖ ^ 2 ∂μ) := by
  have hmean : Integrable (fun ω => ⟪δ ω, ∑ a, q a • Z a ω⟫_ℝ) μ := by
    simp only [inner_sum, real_inner_smul_right]
    exact integrable_finsetSum Finset.univ fun a _ =>
      (integrable_inner_of_memLp hδ (hZ a)).const_mul (q a)
  simp_rw [inner_sub_right]
  rw [integral_sub (integrable_inner_of_memLp hδ hY) hmean]
  exact (abs_sub _ _).trans (add_le_add (abs_integral_projected_inner_le hPδ hY hP hPY)
    (abs_integral_projected_mean_inner_le q hq Q hδ Z hZ hQ hQZ))

end Networks.HeatReplace
