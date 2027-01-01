import Networks.HeatDensity

/-! Quadratic bounds and Gaussian tails for a fixed covariance and finite input law. -/

noncomputable section

open Letters.Channel Matrix
open scoped BigOperators

namespace Networks.Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

private theorem continuous_quadratic_form (H : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadratic H) := by
  unfold quadratic mulVec dotProduct
  fun_prop

theorem quadratic_smul (H : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (x : Space n) :
    quadratic H (r • x) = r ^ 2 * quadratic H x := by
  change (r • (fun i => x i)) ⬝ᵥ (H *ᵥ (r • (fun i => x i))) = _
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq]
  rfl

private theorem quadratic_rescale (H : Matrix (Fin n) (Fin n) ℝ) {x : Space n}
    (hx : x ≠ 0) :
    quadratic H x = quadratic H (‖x‖⁻¹ • x) * ‖x‖ ^ 2 := by
  rw [mul_comm, ← quadratic_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

private theorem mem_unit_sphere {x : Space n} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Space n) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The lower bound is uniform in direction, also when the unit sphere is empty. -/
theorem exists_quadratic_lower {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Space n, c * ‖x‖ ^ 2 ≤ quadratic H x := by
  have hpos : ∀ x ∈ Metric.sphere (0 : Space n) 1, 0 < quadratic H x := by
    intro x hx
    have hne : (fun i => x i) ≠ 0 := by
      intro he
      have hx0 : x = 0 := by ext i; exact congrFun he i
      simp [hx0] at hx
    simpa [quadratic] using hH.dotProduct_mulVec_pos hne
  obtain ⟨c, hc, h⟩ := (isCompact_sphere (0 : Space n) 1).exists_forall_le'
    (continuous_quadratic_form H).continuousOn hpos
  refine ⟨c, hc, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, quadratic]
  rw [quadratic_rescale H hx]
  exact mul_le_mul_of_nonneg_right (h _ (mem_unit_sphere hx)) (sq_nonneg _)

/-- The upper bound does not require symmetry or positive definiteness. -/
theorem exists_abs_quadratic_upper (H : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n, |quadratic H x| ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Space n) 1).bddAbove_image
    (continuous_quadratic_form H).abs.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, quadratic]
  rw [quadratic_rescale H hx, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
  exact mul_le_mul_of_nonneg_right
    ((hC ⟨_, mem_unit_sphere hx, rfl⟩).trans (le_max_left _ _)) (sq_nonneg _)

private theorem norm_sub_sq_bound (x m : Space n) :
    ‖x - m‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖m‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x m) 2
  nlinarith [sq_nonneg (‖x‖ - ‖m‖)]

theorem exists_abs_log_gaussianDensity_le {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (m : Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Space n,
      |Real.log (gaussianDensity H (y - m))| ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨K, hK, hb⟩ := exists_abs_quadratic_upper H⁻¹
  let L := |Real.log (gaussianNormalizer H)|
  have hL : 0 ≤ L := abs_nonneg _
  refine ⟨L + K * (1 + ‖m‖ ^ 2), by positivity, fun y => ?_⟩
  rw [gaussianDensity, Real.log_mul (gaussianNormalizer_pos hH).ne'
    (Real.exp_pos _).ne', Real.log_exp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs := (hb (y - m)).trans (mul_le_mul_of_nonneg_left (norm_sub_sq_bound y m) hK.le)
  change L + _ ≤ _
  linarith [mul_nonneg hL (sq_nonneg ‖y‖),
    mul_nonneg (mul_nonneg hK.le (sq_nonneg ‖m‖)) (sq_nonneg ‖y‖)]

/-- Uniform component bounds pass to the mixture before taking the logarithm.
This avoids dividing by a weight that could vanish. -/
theorem exists_abs_log_mixtureDensity_le {p : Ω → ℝ} (X : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Space n,
      |Real.log (mixtureDensity p X H y)| ≤ C * (1 + ‖y‖ ^ 2) := by
  choose K _ hK using fun ω => exists_abs_log_gaussianDensity_le hH (X ω)
  obtain ⟨B, hB⟩ := Finite.exists_le K
  refine ⟨max B 1, lt_max_of_lt_right zero_lt_one, fun y => ?_⟩
  let L := max B 1 * (1 + ‖y‖ ^ 2)
  have he (ω : Ω) : -L ≤ Real.log (gaussianDensity H (y - X ω)) ∧
      Real.log (gaussianDensity H (y - X ω)) ≤ L :=
    abs_le.mp ((hK ω y).trans
      (mul_le_mul_of_nonneg_right ((hB ω).trans (le_max_left _ _)) (by positivity)))
  have hpos := mixtureDensity_pos X hH hp hp1 y
  refine abs_le.mpr ⟨(Real.le_log_iff_exp_le hpos).mpr ?_, (Real.log_le_iff_le_exp hpos).mpr ?_⟩
  · calc
      Real.exp (-L) = ∑ ω, p ω * Real.exp (-L) := by rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ mixtureDensity p X H y := Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (gaussianDensity_pos hH _)).mp (he ω).1) (hp ω)
  · calc
      mixtureDensity p X H y ≤ ∑ ω, p ω * Real.exp L := Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left
          ((Real.log_le_iff_le_exp (gaussianDensity_pos hH _)).mp (he ω).2) (hp ω)
      _ = Real.exp L := by rw [← Finset.sum_mul, hp1, one_mul]

/-- A common quadratic lower bound for the precision matrices yields a common
decay rate. The amplitude keeps track of the translation. -/
theorem gaussianDensity_shift_le {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x : Space n, c * ‖x‖ ^ 2 ≤ quadratic H⁻¹ x)
    (m y : Space n) :
    gaussianDensity H (y - m) ≤
      gaussianNormalizer H * Real.exp (c * ‖m‖ ^ 2 / 2) * Real.exp (-(c / 4) * ‖y‖ ^ 2) := by
  have hs : ‖y‖ ^ 2 ≤ 2 * (‖y - m‖ ^ 2 + ‖m‖ ^ 2) := by
    simpa using norm_sub_sq_bound (y - m) (-m)
  rw [gaussianDensity, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (gaussianNormalizer_pos hH).le
  exact Real.exp_le_exp.mpr (by linarith [hb (y - m), mul_le_mul_of_nonneg_left hs hc])

theorem exists_gaussianDensity_decay {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (m : Space n) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ y : Space n,
      gaussianDensity H (y - m) ≤ C * Real.exp (-c * ‖y‖ ^ 2) := by
  obtain ⟨c, hc, hb⟩ := exists_quadratic_lower hH.inv
  exact ⟨c / 4, by positivity, _, mul_pos (gaussianNormalizer_pos hH) (Real.exp_pos _),
    gaussianDensity_shift_le hH hc.le hb m⟩

theorem exists_mixtureDensity_decay {p : Ω → ℝ} (X : Ω → Space n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ y : Space n,
      mixtureDensity p X H y ≤ C * Real.exp (-c * ‖y‖ ^ 2) := by
  obtain ⟨c, hc, hb⟩ := exists_quadratic_lower hH.inv
  obtain ⟨B, hB⟩ := Finite.exists_le fun ω =>
    gaussianNormalizer H * Real.exp (c * ‖X ω‖ ^ 2 / 2)
  refine ⟨c / 4, by positivity, max B 1, lt_max_of_lt_right zero_lt_one, fun y => ?_⟩
  let L := max B 1 * Real.exp (-(c / 4) * ‖y‖ ^ 2)
  calc
    mixtureDensity p X H y ≤ ∑ ω, p ω * L := by
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
      exact (gaussianDensity_shift_le hH hc.le hb (X ω) y).trans
        (mul_le_mul_of_nonneg_right ((hB ω).trans (le_max_left _ _)) (Real.exp_pos _).le)
    _ = L := by rw [← Finset.sum_mul, hp1, one_mul]

end Networks.Heat
