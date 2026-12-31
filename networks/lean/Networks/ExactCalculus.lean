import Networks.ExactBase

/-! Derivatives and the maximization of the exact relay converse bound. -/

noncomputable section

namespace Networks.Exact

open Set

private theorem f_argument_pos {l u p : ℝ} (hl : 0 < l) (hu : 0 < u) :
    0 < 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p) := by
  positivity

theorem j_hasDerivAt {l p : ℝ} (hp : 0 ≤ p) :
    HasDerivAt (j l) (l ^ 2 / (2 * (1 + l ^ 2 * p))) p := by
  have harg : 0 < 1 + l ^ 2 * p := by positivity
  have hlin : HasDerivAt (fun x : ℝ => 1 + l ^ 2 * x) (l ^ 2) p := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id p).const_mul (l ^ 2)).const_add 1
  unfold j
  convert (hlin.log harg.ne').div_const 2 using 1
  simp only [div_div]
  ring

theorem f_hasDerivAt {l u p : ℝ} (hl : 0 < l) (hu : 0 < u) (hp : p < 1) :
    HasDerivAt (f l u)
      (-(l * u) / (2 * Real.sqrt (1 - p) *
        (1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p)))) p := by
  have hsqrt : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.2 (sub_pos.2 hp)
  have harg : 0 < 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p) :=
    f_argument_pos hl hu
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p :=
    (hasDerivAt_id p).const_sub 1
  have hinner := (((hsub.sqrt (sub_pos.2 hp).ne').const_mul (2 * l * u)).const_add
    (1 + l ^ 2 + u ^ 2))
  unfold f
  convert (hinner.log harg.ne').div_const 2 using 1
  field_simp [hsqrt.ne', harg.ne']

theorem j_deriv_pos {l p : ℝ} (hl : 0 < l) (hp : 0 ≤ p) :
    0 < deriv (j l) p := by
  rw [(j_hasDerivAt hp).deriv]
  positivity

theorem f_deriv_neg {l u p : ℝ} (hl : 0 < l) (hu : 0 < u) (hp : p < 1) :
    deriv (f l u) p < 0 := by
  have hsqrt : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.2 (sub_pos.2 hp)
  have harg : 0 < 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p) :=
    f_argument_pos hl hu
  rw [(f_hasDerivAt hl hu hp).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hl hu)) (by positivity)

theorem j_continuousOn (l : ℝ) : ContinuousOn (j l) (Icc 0 1) :=
  fun _ hp => (j_hasDerivAt hp.1).continuousAt.continuousWithinAt

theorem f_continuous {l u : ℝ} (hl : 0 < l) (hu : 0 < u) : Continuous (f l u) := by
  refine continuous_iff_continuousAt.2 (fun p => ?_)
  have harg : ContinuousAt (fun x : ℝ =>
      1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - x)) p := by
    fun_prop
  have hlog : ContinuousAt (fun x : ℝ =>
      Real.log (1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - x))) p :=
    (Real.continuousAt_log (f_argument_pos (p := p) hl hu).ne').comp_of_eq harg rfl
  exact hlog.div_const 2

theorem j_strictMonoOn {l : ℝ} (hl : 0 < l) : StrictMonoOn (j l) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (j_continuousOn l)
  intro p hp
  rw [interior_Icc] at hp
  exact j_deriv_pos hl hp.1.le

theorem f_strictAntiOn {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    StrictAntiOn (f l u) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) (f_continuous hl hu).continuousOn
  intro p hp
  rw [interior_Icc] at hp
  exact f_deriv_neg hl hu hp.2

/-- The slope bound on the interval used to choose the power split. -/
theorem abs_f_deriv_div_j_deriv_le {l u p : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hp : p ∈ Icc 0 (2 / 3)) :
    |deriv (f l u) p| / deriv (j l) p ≤ Real.sqrt 3 * (u / l) := by
  have hp1 : p < 1 := hp.2.trans_lt (by norm_num)
  let s := Real.sqrt (1 - p)
  let J := 1 + l ^ 2 * p
  let F := 1 + l ^ 2 + u ^ 2 + 2 * l * u * s
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.2 hp1)
  have hJ : 0 < J := by dsimp [J]; have := hp.1; positivity
  have hF : 0 < F := f_argument_pos hl hu
  have hJF : J ≤ F := by
    have hpow : l ^ 2 * p ≤ l ^ 2 := mul_le_of_le_one_right (sq_nonneg l) hp1.le
    have hu₂ : 0 ≤ u ^ 2 := sq_nonneg u
    have hs' : 0 ≤ 2 * l * u * s := by positivity
    dsimp [J, F]
    linarith only [hpow, hu₂, hs']
  have hs3 : 1 ≤ Real.sqrt 3 * s := by
    dsimp [s]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ 3 * (1 - p) by
      linarith only [hp.2])
  have hfrac : J / (s * F) ≤ Real.sqrt 3 := by
    apply (div_le_iff₀ (mul_pos hs hF)).2
    exact hJF.trans (by
      simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hs3 hF.le)
  rw [abs_of_neg (f_deriv_neg hl hu hp1), (j_hasDerivAt hp.1).deriv,
    (f_hasDerivAt hl hu hp1).deriv]
  change (-(-(l * u) / (2 * s * F))) / (l ^ 2 / (2 * J)) ≤ Real.sqrt 3 * (u / l)
  calc
    _ = J / (s * F) * (u / l) := by field_simp [hl.ne', hs.ne', hJ.ne', hF.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (div_nonneg hu.le hl.le)

private theorem before_root_strictMonoOn {l u a : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hslope : Real.sqrt 3 * (u / l) < a) :
    StrictMonoOn (fun p => (1 - a) * f l u p + a * j l p) (Icc 0 (2 / 3)) := by
  have ha0 : 0 ≤ a := (show 0 ≤ Real.sqrt 3 * (u / l) by positivity).trans hslope.le
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (2 / 3))
  · intro p hp
    exact (((f_continuous hl hu).continuousAt.const_mul (1 - a)).add
      ((j_hasDerivAt hp.1).continuousAt.const_mul a)).continuousWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have hp1 : p < 1 := hp.2.trans (by norm_num)
    have hdf := f_hasDerivAt hl hu hp1
    have hdj := j_hasDerivAt (l := l) hp.1.le
    have hderiv : deriv (fun x => (1 - a) * f l u x + a * j l x) p =
        (1 - a) * deriv (f l u) p + a * deriv (j l) p := by
      rw [hdf.deriv, hdj.deriv]
      exact ((hdf.const_mul (1 - a)).add (hdj.const_mul a)).deriv
    have hpos := j_deriv_pos hl hp.1.le
    have hneg := f_deriv_neg hl hu hp1
    have hbound := abs_f_deriv_div_j_deriv_le hl hu ⟨hp.1.le, hp.2.le⟩
    have habs : |deriv (f l u) p| < a * deriv (j l) p :=
      ((div_le_iff₀ hpos).1 hbound).trans_lt (mul_lt_mul_of_pos_right hslope hpos)
    have hscaled : (1 - a) * |deriv (f l u) p| ≤ |deriv (f l u) p| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1 - a ≤ 1 by linarith only [ha0]) (abs_nonneg (deriv (f l u) p))
    have hlt := hscaled.trans_lt habs
    rw [abs_of_neg hneg] at hlt
    rw [hderiv]
    linarith only [hlt]

/-- Every admissible split gives a converse bound at most the value at the root. -/
theorem envelope_le {l u p pstar S G w a : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hslope : Real.sqrt 3 * (u / l) < a)
    (hp : p ∈ Icc 0 1) (hstar : pstar ∈ Icc 0 (2 / 3))
    (hroot : j l pstar + w - f l u pstar = G) :
    S + f l u p - a * max (G - w + f l u p - j l p) 0 ≤ S + f l u pstar := by
  have ha0 : 0 ≤ a := (show 0 ≤ Real.sqrt 3 * (u / l) by positivity).trans hslope.le
  by_cases h : p ≤ pstar
  · have hmono := (before_root_strictMonoOn hl hu hslope).monotoneOn
      (show p ∈ Icc 0 (2 / 3) from ⟨hp.1, h.trans hstar.2⟩) hstar h
    have hbound := mul_le_mul_of_nonneg_left (le_max_left (G - w + f l u p - j l p) 0) ha0
    have hroot' := congrArg (a * ·) hroot
    linarith only [hmono, hbound, hroot']
  · have hstar' : pstar ∈ Icc 0 1 := ⟨hstar.1, hstar.2.trans (by norm_num)⟩
    have hf := (f_strictAntiOn hl hu).antitoneOn hstar' hp (le_of_not_ge h)
    have hpenalty : 0 ≤ a * max (G - w + f l u p - j l p) 0 :=
      mul_nonneg ha0 (le_max_right _ _)
    linarith only [hf, hpenalty]

/-- The converse bound attains its maximum at the power split solving the rate equation. -/
theorem envelope_isGreatest {l u pstar S G w a : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hslope : Real.sqrt 3 * (u / l) < a) (hstar : pstar ∈ Icc 0 (2 / 3))
    (hroot : j l pstar + w - f l u pstar = G) :
    IsGreatest ((fun p => S + f l u p - a * max (G - w + f l u p - j l p) 0) ''
      Icc 0 1) (S + f l u pstar) := by
  constructor
  · have hgap : G - w + f l u pstar - j l pstar = 0 := by linarith only [hroot]
    refine ⟨pstar, ⟨hstar.1, hstar.2.trans (by norm_num)⟩, ?_⟩
    simp [hgap]
  · rintro _ ⟨p, hp, rfl⟩
    exact envelope_le hl hu hslope hp hstar hroot

end Networks.Exact
