import Networks.ExactBase

/-!
The split equation has one solution on the physical power interval. The
endpoint estimates use finite differences of the logarithm.
-/

open Set

noncomputable section

namespace Networks.Exact

private theorem split_j_lt {l p q : ℝ} (hl : 0 < l) (hp : 0 ≤ p) (hpq : p < q) :
    j l p < j l q := by
  unfold j
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.log_lt_log (by positivity)
  linarith only [mul_lt_mul_of_pos_left hpq (pow_pos hl 2)]

private theorem split_f_antitoneOn {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    AntitoneOn (f l u) (Icc (0 : ℝ) 1) := by
  intro p _ q _ hpq
  have hs := Real.sqrt_le_sqrt (show 1 - q ≤ 1 - p by linarith only [hpq])
  unfold f
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * l * u by positivity)]

private theorem split_strictMonoOn {l u w : ℝ} (hl : 0 < l) (hu : 0 < u) :
    StrictMonoOn (fun p ↦ j l p + w - f l u p) (Icc 0 1) := by
  intro p hp q hq hpq
  dsimp
  linarith only [split_j_lt hl hp.1 hpq, split_f_antitoneOn hl hu hp hq hpq.le]

private theorem split_continuousOn {l u w : ℝ} (hl : 0 < l) (hu : 0 < u) :
    ContinuousOn (fun p ↦ j l p + w - f l u p) (Icc 0 1) := by
  intro p hp
  have hp₀ : 0 ≤ p := hp.1
  have hj : ContinuousAt (fun q : ℝ ↦ 1 + l ^ 2 * q) p := by fun_prop
  have hf : ContinuousAt
      (fun q : ℝ ↦ 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - q)) p := by fun_prop
  have hj' : ContinuousAt (j l) p := by
    unfold j
    refine ((Real.continuousAt_log ?_).comp hj).div_const 2
    exact (show 0 < 1 + l ^ 2 * p by positivity).ne'
  have hf' : ContinuousAt (f l u) p := by
    unfold f
    refine ((Real.continuousAt_log ?_).comp hf).div_const 2
    exact (show 0 < 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p) by
      positivity).ne'
  exact ((hj'.add continuousAt_const).sub hf').continuousWithinAt

/-- The rise in the private rate controls the displacement from the midpoint. -/
theorem split_j_diff {l G₀ p q : ℝ} (hG₀ : 0 < G₀) (hG₀small : G₀ < 1 / 20)
    (hlower : G₀ < l ^ 2) (hupper : l ^ 2 < 11 / 10 * G₀)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    9 / 20 * G₀ * (q - p) ≤ j l q - j l p := by
  let x := 1 + l ^ 2 * p
  let y := 1 + l ^ 2 * q
  have hx : 0 < x := by dsimp [x]; positivity
  have hq₀ := hp.trans hpq
  have hy : 0 < y := by dsimp [y]; positivity
  have hymax : y ≤ 11 / 10 := by
    dsimp [y]
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg l), hG₀small, hupper]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  have hratio : x / y ≤ 1 - 9 / 10 * G₀ * (q - p) := by
    rw [div_le_iff₀ hy]
    have hcoef : 9 / 10 * G₀ * y ≤ l ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hymax (show 0 ≤ 9 / 10 * G₀ by positivity)
      nlinarith only [h, hG₀, hlower]
    have hmul := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hpq)
    dsimp [x, y] at hmul ⊢
    nlinarith only [hmul]
  change _ ≤ Real.log y / 2 - Real.log x / 2
  linarith only [hlog, hratio]

/-- At the upper bracketing split the private rate is below 37% of the center deficit. -/
theorem split_j_upper {l G₀ : ℝ} (hG₀ : 0 < G₀) (hupper : l ^ 2 < 11 / 10 * G₀) :
    j l (2 / 3) < 37 / 100 * G₀ := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + l ^ 2 * (2 / 3 : ℝ) by positivity)
  unfold j
  linarith only [hlog, hupper, hG₀]

/-- The tuning inequalities bracket the unique feasible split between one third and two thirds. -/
theorem exists_split {l u w G G₀ : ℝ}
    (hG₀ : 0 < G₀) (hG₀small : G₀ < 1 / 20) (hl : 0 < l) (hu : 0 < u)
    (hlower : G₀ < l ^ 2) (hupper : l ^ 2 < 11 / 10 * G₀)
    (hw : |w - G₀ - f l u (1 / 2) + j l (1 / 2)| < G₀ / 100)
    (hG : |G - G₀| < G₀ / 100) :
    ∃ p ∈ Ioo (1 / 3 : ℝ) (2 / 3), j l p + w - f l u p = G ∧ 0 < j l p ∧
      j l p < G ∧ ∀ q ∈ Icc (0 : ℝ) 1, j l q + w - f l u q = G → q = p := by
  let F : ℝ → ℝ := fun p ↦ j l p + w - f l u p
  have hm := abs_lt.mp hw
  have hg := abs_lt.mp hG
  have hmidlo : G - G₀ / 50 < F (1 / 2) := by dsimp [F]; linarith only [hm.1, hg.2]
  have hmidhi : F (1 / 2) < G + G₀ / 50 := by dsimp [F]; linarith only [hm.2, hg.1]
  have hleft : (1 / 3 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  have hmid : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  have hright : (2 / 3 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  have hlo : F (1 / 3) < G := by
    have hj := split_j_diff hG₀ hG₀small hlower hupper
      (p := 1 / 3) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hf := split_f_antitoneOn hl hu hleft hmid (by norm_num)
    dsimp [F] at hmidhi ⊢
    linarith only [hj, hf, hmidhi, hG₀]
  have hhi : G < F (2 / 3) := by
    have hj := split_j_diff hG₀ hG₀small hlower hupper
      (p := 1 / 2) (q := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    have hf := split_f_antitoneOn hl hu hmid hright (by norm_num)
    dsimp [F] at hmidlo ⊢
    linarith only [hj, hf, hmidlo, hG₀]
  have hsub : Icc (1 / 3 : ℝ) (2 / 3) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hc : ContinuousOn F (Icc (1 / 3 : ℝ) (2 / 3)) :=
    (split_continuousOn (w := w) hl hu).mono hsub
  obtain ⟨p, hp, heq⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3) hc ⟨hlo.le, hhi.le⟩
  have hp' : p ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
    refine ⟨hp.1.lt_of_ne ?_, hp.2.lt_of_ne ?_⟩
    · intro he
      rw [← he] at heq
      exact hlo.ne heq
    · intro he
      rw [he] at heq
      exact hhi.ne heq.symm
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 1 / 3).trans hp'.1
  have hjpos : 0 < j l p := by
    unfold j
    exact half_pos (Real.log_pos (by linarith only [mul_pos (pow_pos hl 2) hp₀]))
  have hjhi : j l p ≤ j l (2 / 3) := (split_j_lt hl hp₀.le hp'.2).le
  refine ⟨p, hp', heq, hjpos, ?_, ?_⟩
  · linarith only [hjhi, split_j_upper hG₀ hupper, hg.1, hG₀]
  · intro q hq hqeq
    exact (split_strictMonoOn hl hu).injOn hq (hsub hp) (hqeq.trans heq.symm)

/-- Uniqueness holds throughout the full physical interval. -/
theorem existsUnique_split {l u w G G₀ : ℝ}
    (hG₀ : 0 < G₀) (hG₀small : G₀ < 1 / 20) (hl : 0 < l) (hu : 0 < u)
    (hlower : G₀ < l ^ 2) (hupper : l ^ 2 < 11 / 10 * G₀)
    (hw : |w - G₀ - f l u (1 / 2) + j l (1 / 2)| < G₀ / 100)
    (hG : |G - G₀| < G₀ / 100) :
    ∃! p, p ∈ Icc (0 : ℝ) 1 ∧ j l p + w - f l u p = G := by
  obtain ⟨p, hp, heq, _, _, huniq⟩ := exists_split hG₀ hG₀small hl hu hlower hupper hw hG
  have hp' : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans hp.1.le, hp.2.le.trans (by norm_num)⟩
  exact ⟨p, ⟨hp', heq⟩, fun q hq ↦ huniq q hq.1 hq.2⟩

end Networks.Exact
