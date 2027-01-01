import Networks.ExactPredict

/-!
A linear predictor gives the common split for J and Z. Since the chain
J–W–Y allows h(J | W) ≤ h(J | Y), use a multiple of Y to predict X.
No choice of a version of the conditional expectation is needed.
-/

noncomputable section
namespace Networks.Exact

open MeasureTheory Letters.Channel Letters.Smoothed Letters.OutputDivergence
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {X Y : Ω → Space n}

def cross (μ : Measure Ω) (X Y : Ω → Space n) : ℝ :=
  (∫ w, ⟪X w, Y w⟫ ∂μ) / (n : ℝ)

def mix (l u : ℝ) (X Y : Ω → Space n) : Ω → Space n :=
  fun w => l • X w + u • Y w

def scale (l : ℝ) (X : Ω → Space n) : Ω → Space n := fun w => l • X w

theorem scale_energy (l : ℝ) (iX : Integrable (fun w => ‖X w‖ ^ 2) μ) :
    Integrable (fun w => ‖scale l X w‖ ^ 2) μ := by
  simp only [scale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact iX.const_mul _

theorem scale_power (l : ℝ) :
    wordPower μ n (scale l X) = l ^ 2 * wordPower μ n X := by
  simp only [scale, wordPower, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    integral_const_mul, mul_div_assoc]

theorem mix_energy (l u : ℝ) (hX : Measurable X) (hY : Measurable Y)
    (iX : Integrable (fun w => ‖X w‖ ^ 2) μ) (iY : Integrable (fun w => ‖Y w‖ ^ 2) μ) :
    Integrable (fun w => ‖mix l u X Y w‖ ^ 2) μ := by
  have x := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr iX
  have y := (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr iY
  have hm : Measurable (mix l u X Y) := by unfold mix; fun_prop
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp
    ((x.const_smul l).add (y.const_smul u))

theorem mix_power (l u : ℝ) (hX : Measurable X) (hY : Measurable Y)
    (iX : Integrable (fun w => ‖X w‖ ^ 2) μ) (iY : Integrable (fun w => ‖Y w‖ ^ 2) μ) :
    wordPower μ n (mix l u X Y) =
      l^2 * wordPower μ n X + u^2 * wordPower μ n Y + 2*l*u*cross μ X Y := by
  have x := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr iX
  have y := (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr iY
  have iXY : Integrable (fun w => ⟪X w, Y w⟫) μ :=
    (x.norm.integrable_mul y.norm).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun w => norm_inner_le_norm (𝕜 := ℝ) (X w) (Y w))
  unfold wordPower mix cross
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  rw [integral_add ((iX.const_mul _).fun_add (((iXY.const_mul _).const_mul _).const_mul _))
    (iY.const_mul _), integral_add (iX.const_mul _) (((iXY.const_mul _).const_mul _).const_mul _)]
  simp only [integral_const_mul]
  ring

variable [IsProbabilityMeasure μ]

def output (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Space n) : ℝ :=
  (entropy μ X - noise n) / (n : ℝ)

def givenY (μ : Measure Ω) [IsProbabilityMeasure μ] (l : ℝ) (X Y : Ω → Space n) : ℝ :=
  (entropyGiven μ Y (scale l X) - noise n) / (n : ℝ)

set_option maxHeartbeats 800000 in
theorem common_split {l u : ℝ} (hl : 0 < l) (hu : 0 < u) (hn : 0 < n)
    (hX : Measurable X) (hY : Measurable Y)
    (iX : Integrable (fun w => ‖X w‖ ^ 2) μ) (iY : Integrable (fun w => ‖Y w‖ ^ 2) μ)
    (pX : wordPower μ n X ≤ 1) (pY : wordPower μ n Y ≤ 1) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, givenY μ l X Y ≤ j l p ∧ output μ (mix l u X Y) ≤ f l u p := by
  let β := cross μ X Y
  let p := 1 - β^2
  have hbound (a b : ℝ) :
      wordPower μ n (mix a b X Y) ≤ a^2 + b^2 + 2*a*b*β := by
    rw [mix_power a b hX hY iX iY]
    exact add_le_add_left (add_le_add (by simpa using mul_le_mul_of_nonneg_left pX (sq_nonneg a))
      (by simpa using mul_le_mul_of_nonneg_left pY (sq_nonneg b))) _
  have hp : 0 ≤ p := by
    have hu' := hbound 1 (-β)
    have h0 := wordPower_nonneg (μ := μ) (n := n) (by positivity) (mix 1 (-β) X Y)
    dsimp [p]
    linarith only [hu', h0]
  have hp' : p ≤ 1 := sub_le_self _ (sq_nonneg _)
  refine ⟨p, ⟨hp, hp'⟩, ?_, ?_⟩
  · let V := mix l (-(l*β)) X Y
    have hV : Measurable V := by unfold V mix; fun_prop
    have iV := mix_energy l (-(l*β)) hX hY iX iY
    have hpred : scale l X = fun w => V w + (l*β) • Y w := by
      funext w
      dsimp [scale, V, mix]
      module
    have hcap : wordPower μ n V ≤ l^2 * p := by
      dsimp [V, p]
      linarith only [hbound l (-(l*β))]
    have hpos := wordPower_nonneg (μ := μ) (n := n) (by positivity) V
    have htr := entropyGiven_translate (μ := μ) hY hV
      (show Measurable (fun y : Space n => (l*β) • y) by fun_prop)
    unfold givenY j
    rw [hpred, htr]
    apply (div_le_div_of_nonneg_right
      (sub_le_sub_right (entropyGiven_le_entropy hY hV iV) (noise n)) (Nat.cast_nonneg n)).trans
    apply (gaussianSmoothedGain_le hn hV iV).trans
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (by linarith only [hcap])) (by norm_num)
  · have hm : Measurable (mix l u X Y) := by unfold mix; fun_prop
    have hs : β ≤ Real.sqrt (1-p) := by
      rw [show 1-p = β^2 by dsimp [p]; ring, Real.sqrt_sq_eq_abs]
      exact le_abs_self _
    have hb := wordPower_nonneg (μ := μ) (n := n) (by positivity) (mix l u X Y)
    unfold output f
    apply (gaussianSmoothedGain_le hn hm (mix_energy l u hX hY iX iY)).trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.log_le_log (by positivity)
    have hmult := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*l*u by positivity)
    linarith only [hbound l u, hmult]

end Networks.Exact

#print axioms Networks.Exact.common_split
