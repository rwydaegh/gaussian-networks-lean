import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! The two-term scalar readout in the no-meter construction. -/

noncomputable section

namespace Networks

open Filter Set
open scoped Topology

/-- The two direct Gaussian terms, in twice-nats, at calibration `a` and rank `x`. -/
def W (a x : ℝ) : ℝ :=
  x * Real.log (1 + a / x) + (1 - x) * Real.log (1 + (1 - a) / (1 - x))

/-- The scalar function appearing in the readout slope. -/
def phi (t : ℝ) : ℝ := Real.log (1 + t) - t / (1 + t)

theorem phi_hasDerivAt {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt phi (t / (1 + t) ^ 2) t := by
  have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 t :=
    (hasDerivAt_id t).const_add 1
  convert (hlin.log ht.ne').sub ((hasDerivAt_id t).div hlin ht.ne') using 1
  · rfl
  · simp only [id_eq]
    field_simp [ht.ne']
    ring

theorem phi_strictMonoOn : StrictMonoOn phi (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · intro t ht
    have ht' : 0 < t := ht
    exact (phi_hasDerivAt (by positivity : 0 < 1 + t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have ht' : 0 < t := ht
    rw [(phi_hasDerivAt (by positivity : 0 < 1 + t)).deriv]
    positivity

private theorem weightedLog_hasDerivAt {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y * Real.log (1 + b / y)) (phi (b / x)) x := by
  have hlog : 0 < 1 + b / x := by positivity
  have hfrac : HasDerivAt (fun y : ℝ => b / y) ((0 * x - b * 1) / x ^ 2) x :=
    (hasDerivAt_const x b).div (hasDerivAt_id x) hx.ne'
  convert (hasDerivAt_id x).mul ((hfrac.const_add 1).log hlog.ne') using 1
  · rfl
  · simp only [phi, id_eq, one_mul, zero_mul, zero_sub, mul_one]
    field_simp [hx.ne', hlog.ne']
    ring

theorem W_hasDerivAt {a x : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : 0 < x)
    (hx1 : x < 1) : HasDerivAt (W a) (phi (a / x) - phi ((1 - a) / (1 - x))) x := by
  have hright := (weightedLog_hasDerivAt (sub_pos.mpr ha1) (sub_pos.mpr hx1)).comp x
    ((hasDerivAt_id x).const_sub 1)
  convert (weightedLog_hasDerivAt ha hx).add hright using 1
  · rfl
  · simp [sub_eq_add_neg]

theorem W_deriv_pos {a x : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : 0 < x) (hxa : x < a) :
    0 < deriv (W a) x := by
  have hx1 := hxa.trans ha1
  rw [(W_hasDerivAt ha ha1 hx hx1).deriv]
  apply sub_pos.mpr
  have hleft : 0 < a / x := by positivity
  have hright : 0 < (1 - a) / (1 - x) := by positivity
  apply phi_strictMonoOn hright hleft
  exact ((div_lt_one (sub_pos.mpr hx1)).mpr (sub_lt_sub_left hxa 1)).trans
    ((one_lt_div hx).mpr hxa)

theorem W_strictMonoOn {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    StrictMonoOn (W a) (Set.Ioo 0 a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) a)
  · intro x hx
    exact (W_hasDerivAt ha ha1 hx.1 (hx.2.trans ha1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact W_deriv_pos ha ha1 hx.1 hx.2

theorem W_continuousOn {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ContinuousOn (W a) (Set.Ioc 0 a) := by
  intro x hx
  exact (W_hasDerivAt ha ha1 hx.1 (hx.2.trans_lt ha1)).continuousAt.continuousWithinAt

theorem W_self {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : W a a = Real.log 2 := by
  rw [W, div_self ha.ne', div_self (sub_pos.mpr ha1).ne', one_add_one_eq_two, ← add_mul]
  simp

/-- At every interior rank, approaching from below preserves the readout in the limit. -/
theorem W_tendsto_left {a x : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : 0 < x)
    (hx1 : x < 1) : Tendsto (W a) (𝓝[<] x) (𝓝 (W a x)) :=
  (W_hasDerivAt ha ha1 hx hx1).continuousAt.continuousWithinAt

private theorem slope_continuousAt_calibration {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ContinuousAt (fun a : ℝ => phi (a / x) - phi ((1 - a) / (1 - x))) x := by
  have hleft : ContinuousAt (fun a : ℝ => a / x) x := continuousAt_id.div_const x
  have hright : ContinuousAt (fun a : ℝ => (1 - a) / (1 - x)) x :=
    (continuousAt_const.sub continuousAt_id).div_const _
  have hφ : ContinuousAt phi 1 := (phi_hasDerivAt (by norm_num : 0 < 1 + (1 : ℝ))).continuousAt
  have hleftφ := hφ.comp_of_eq hleft (div_self hx.ne')
  have hrightφ := hφ.comp_of_eq hright (div_self (sub_pos.mpr hx1).ne')
  exact hleftφ.sub hrightφ

/-- The rational parametrization gives a point strictly between `x` and `y`. -/
private theorem rational_squares_between {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ 1) : ∃ s t : ℚ, 0 < s ∧ 0 < t ∧ s ^ 2 + t ^ 2 = 1 ∧
      x < (s : ℝ) ^ 2 ∧ (s : ℝ) ^ 2 < y := by
  let r := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.2 hx
  have hr1 : r < 1 := by
    have h := Real.sqrt_lt_sqrt hx.le (hxy.trans_le hy)
    simpa [r] using h
  have hrsq : r ^ 2 = x := Real.sq_sqrt hx.le
  let c := Real.sqrt ((1 - r) / (1 + r))
  have hcratio : 0 < (1 - r) / (1 + r) := div_pos (sub_pos.mpr hr1) (by positivity)
  have hc : 0 < c := Real.sqrt_pos.2 hcratio
  have hc1 : c < 1 := by
    have h := Real.sqrt_lt_sqrt hcratio.le
      ((div_lt_one (by positivity : 0 < 1 + r)).mpr (by linarith))
    simpa [c] using h
  have hcsq : c ^ 2 = (1 - r) / (1 + r) := Real.sq_sqrt hcratio.le
  have hcmul : c ^ 2 * (1 + r) = 1 - r := (eq_div_iff (by positivity)).mp hcsq
  let f (z : ℝ) := ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2
  have hfcont : ContinuousAt f c := by
    unfold f
    fun_prop (disch := positivity)
  have hfc : f c = x := by
    have heq : (1 - c ^ 2) / (1 + c ^ 2) = r := by
      apply (div_eq_iff (by positivity)).mpr
      nlinarith only [hcmul]
    change ((1 - c ^ 2) / (1 + c ^ 2)) ^ 2 = x
    rw [heq, hrsq]
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hfcont (y - x) (sub_pos.mpr hxy)
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn
    (max_lt hc (sub_lt_self c hδ) : max 0 (c - δ) < c)
  have hq0 : 0 < (q : ℝ) := (le_max_left _ _).trans_lt hqlo
  have hq1 : (q : ℝ) < 1 := hqhi.trans hc1
  have hqclose : dist (q : ℝ) c < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hqhi)]
    have hlo := (le_max_right 0 (c - δ)).trans_lt hqlo
    linarith
  have hfqhi : f (q : ℝ) < y := by
    have hb := hclose hqclose
    rw [hfc, Real.dist_eq] at hb
    have hup := (abs_lt.mp hb).2
    linarith
  have hfqlo : x < f (q : ℝ) := by
    have hsq : (q : ℝ) ^ 2 < c ^ 2 := by
      have hp := mul_pos (sub_pos.mpr hqhi) (show 0 < c + (q : ℝ) by positivity)
      nlinarith only [hp]
    have hmul := mul_lt_mul_of_pos_right hsq (show 0 < 1 + r by positivity)
    have hlt : r < (1 - (q : ℝ) ^ 2) / (1 + (q : ℝ) ^ 2) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith only [hmul, hcmul]
    change x < ((1 - (q : ℝ) ^ 2) / (1 + (q : ℝ) ^ 2)) ^ 2
    rw [← hrsq]
    exact pow_lt_pow_left₀ hlt hr.le (by norm_num)
  have hq0' : 0 < q := by exact_mod_cast hq0
  have hq1' : q < 1 := by exact_mod_cast hq1
  refine ⟨(1 - q ^ 2) / (1 + q ^ 2), 2 * q / (1 + q ^ 2), ?_, by positivity, ?_, ?_, ?_⟩
  · apply div_pos _ (by positivity)
    nlinarith only [mul_pos (sub_pos.mpr hq1') (show 0 < 1 + q by positivity)]
  · field_simp
    ring
  · push_cast
    exact hfqlo
  · push_cast
    exact hfqhi

/-- Both powers can be positive rational squares, with arbitrarily small positive slope. -/
theorem W_exists_rational_square_calibration {x ε η : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hε : 0 < ε) (hη : 0 < η) : ∃ a s t : ℚ, 0 < s ∧ 0 < t ∧ a = s ^ 2 ∧ 1 - a = t ^ 2 ∧
      x < (a : ℝ) ∧ (a : ℝ) < 1 ∧ (a : ℝ) < x + η ∧
      0 < deriv (W (a : ℝ)) x ∧ deriv (W (a : ℝ)) x < ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (slope_continuousAt_calibration hx hx1) ε hε
  let y := min 1 (min (x + η) (x + δ))
  have hxy : x < y := lt_min hx1 (lt_min (lt_add_of_pos_right _ hη) (lt_add_of_pos_right _ hδ))
  have hy : y ≤ 1 := min_le_left _ _
  obtain ⟨s, t, hs, ht, hst, hxa, hay⟩ := rational_squares_between hx hxy hy
  let a := s ^ 2
  have ha : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by positivity)
  have hax : x < (a : ℝ) := by simpa [a] using hxa
  have ha1 : (a : ℝ) < 1 := by simpa [a] using hay.trans_le hy
  have hsmall : (a : ℝ) < x + η := by
    simpa [a] using hay.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hadd : (a : ℝ) < x + δ := by
    simpa [a] using hay.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a, s, t, hs, ht, rfl, by dsimp [a]; linarith only [hst], hax, ha1, hsmall,
    W_deriv_pos ha ha1 hx hax, ?_⟩
  have hdist : dist (a : ℝ) x < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]
    linarith
  have hbound := hclose hdist
  simp only [div_self hx.ne', div_self (sub_pos.mpr hx1).ne', sub_self, Real.dist_eq,
    sub_zero] at hbound
  rw [(W_hasDerivAt ha ha1 hx hx1).deriv]
  exact (le_abs_self _).trans_lt hbound

end Networks
