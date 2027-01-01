import Networks.ExactCalculus

/-! The local analytic response of the crossing equation. -/

noncomputable section

namespace Networks.Exact

open Filter Set
open scoped Topology

/-- Ratio of the two arguments of the logarithms at the crossing. -/
def splitRatio (G w : ℝ) : ℝ := Real.exp (2 * (G - w))

def offset (l u r : ℝ) : ℝ := u * r / l

def radicand (l u r : ℝ) : ℝ :=
  offset l u r ^ 2 + (1 + l ^ 2 - r * (1 + l ^ 2 + u ^ 2)) / l ^ 2

/-- The nonnegative square-root branch at a crossing in the power interval. -/
def explicitSqrt (l u G w : ℝ) : ℝ :=
  Real.sqrt (radicand l u (splitRatio G w)) - offset l u (splitRatio G w)

private theorem radicand_eq_square_at_root {l u p G w : ℝ}
    (hl : 0 < l) (hu : 0 < u) (hp : p ∈ Icc 0 1)
    (hroot : j l p + w - f l u p = G) :
    radicand l u (splitRatio G w) =
      (Real.sqrt (1 - p) + offset l u (splitRatio G w)) ^ 2 := by
  let s := Real.sqrt (1 - p)
  let r := splitRatio G w
  let A := 1 + l ^ 2 * p
  let B := 1 + l ^ 2 + u ^ 2 + 2 * l * u * s
  have hp0 : 0 ≤ p := hp.1
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < B := by dsimp [B, s]; positivity
  have hs : s ^ 2 = 1 - p := Real.sq_sqrt (sub_nonneg.mpr hp.2)
  have hlog : 2 * (G - w) = Real.log A - Real.log B := by
    change Real.log A / 2 + w - Real.log B / 2 = G at hroot
    linarith
  have hr : r = A / B := by
    calc
      r = Real.exp (2 * (G - w)) := rfl
      _ = Real.exp (Real.log (A / B)) := by rw [Real.log_div ha.ne' hb.ne', hlog]
      _ = A / B := Real.exp_log (div_pos ha hb)
  have hratio : r * B = A := (eq_div_iff hb.ne').mp hr
  change radicand l u r = (s + offset l u r) ^ 2
  calc
    radicand l u r = (s + offset l u r) ^ 2 + (A - r * B) / l ^ 2 := by
      unfold radicand offset A B
      field_simp [hl.ne']
      linear_combination -(l ^ 2) * hs
    _ = _ := by rw [hratio, sub_self, zero_div, add_zero]

private theorem offset_pos {l u G w : ℝ} (hl : 0 < l) (hu : 0 < u) :
    0 < offset l u (splitRatio G w) := by
  unfold offset splitRatio
  positivity

theorem radicand_pos_at_root {l u p G w : ℝ}
    (hl : 0 < l) (hu : 0 < u) (hp : p ∈ Icc 0 1)
    (hroot : j l p + w - f l u p = G) :
    0 < radicand l u (splitRatio G w) := by
  rw [radicand_eq_square_at_root hl hu hp hroot]
  have := offset_pos (G := G) (w := w) hl hu
  positivity

theorem sqrt_eq_explicitSqrt {l u p G w : ℝ}
    (hl : 0 < l) (hu : 0 < u) (hp : p ∈ Icc 0 1)
    (hroot : j l p + w - f l u p = G) :
    Real.sqrt (1 - p) = explicitSqrt l u G w := by
  have hnonneg : 0 ≤ Real.sqrt (1 - p) + offset l u (splitRatio G w) :=
    add_nonneg (Real.sqrt_nonneg _) (offset_pos hl hu).le
  rw [explicitSqrt, radicand_eq_square_at_root hl hu hp hroot, Real.sqrt_sq hnonneg,
    add_sub_cancel_right]

private theorem analyticAt_sqrt_positive {g : ℝ → ℝ} {x : ℝ}
    (hg : AnalyticAt ℝ g x) (hpos : 0 < g x) :
    AnalyticAt ℝ (fun y => Real.sqrt (g y)) x := by
  have he : AnalyticAt ℝ (fun y => Real.exp (Real.log (g y) * (1 / 2))) x :=
    ((hg.log hpos).mul analyticAt_const).rexp
  apply he.congr
  filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

theorem analyticAt_explicitSqrt {l u d w C₀ : ℝ} (hl : 0 < l)
    (hpos : 0 < radicand l u (splitRatio (d - C₀) w)) :
    AnalyticAt ℝ (fun C => explicitSqrt l u (d - C) w) C₀ := by
  have hr : AnalyticAt ℝ (fun C => splitRatio (d - C) w) C₀ := by
    unfold splitRatio
    fun_prop
  have hoffset : AnalyticAt ℝ (fun C => offset l u (splitRatio (d - C) w)) C₀ := by
    unfold offset
    fun_prop (discharger := exact hl.ne')
  have hrad : AnalyticAt ℝ (fun C => radicand l u (splitRatio (d - C) w)) C₀ := by
    have hl2 : l ^ 2 ≠ 0 := pow_ne_zero _ hl.ne'
    unfold radicand
    fun_prop (discharger := exact hl2)
  exact (analyticAt_sqrt_positive hrad hpos).sub hoffset

/-- Any function selecting the interior crossing near `C₀` is analytic at `C₀`. -/
theorem analyticAt_root {l u d w C₀ : ℝ} {p : ℝ → ℝ} (hl : 0 < l) (hu : 0 < u)
    (hroot : ∀ᶠ C in 𝓝 C₀, p C ∈ Ioo 0 1 ∧ j l (p C) + w - f l u (p C) = d - C) :
    AnalyticAt ℝ p C₀ := by
  have h₀ := hroot.self_of_nhds
  have hs := analyticAt_explicitSqrt hl (radicand_pos_at_root hl hu
    ⟨h₀.1.1.le, h₀.1.2.le⟩ h₀.2)
  have hp : AnalyticAt ℝ (fun C => 1 - explicitSqrt l u (d - C) w ^ 2) C₀ :=
    analyticAt_const.sub (hs.pow 2)
  apply hp.congr
  filter_upwards [hroot] with C hC
  rw [← sqrt_eq_explicitSqrt hl hu ⟨hC.1.1.le, hC.1.2.le⟩ hC.2,
    Real.sq_sqrt (sub_nonneg.mpr hC.1.2.le)]
  ring

theorem analyticAt_capacityResponse {l u d w C₀ S : ℝ} {p : ℝ → ℝ}
    (hl : 0 < l) (hu : 0 < u)
    (hroot : ∀ᶠ C in 𝓝 C₀, p C ∈ Ioo 0 1 ∧ j l (p C) + w - f l u (p C) = d - C) :
    AnalyticAt ℝ (fun C => S + f l u (p C)) C₀ := by
  have hp := analyticAt_root hl hu hroot
  have h₀ : p C₀ < 1 := hroot.self_of_nhds.1.2
  have hs := analyticAt_sqrt_positive (analyticAt_const.sub hp) (sub_pos.mpr h₀)
  have harg : AnalyticAt ℝ
      (fun C => 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p C)) C₀ :=
    analyticAt_const.add (analyticAt_const.mul hs)
  have hpos : 0 < 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p C₀) := by
    positivity
  exact analyticAt_const.add ((harg.log hpos).div_const (c := 2))

/-- The derivative of the crossing follows by differentiating its local equation. -/
theorem root_hasDerivAt {l u d w C₀ : ℝ} {p : ℝ → ℝ} (hl : 0 < l) (hu : 0 < u)
    (hroot : ∀ᶠ C in 𝓝 C₀, p C ∈ Ioo 0 1 ∧ j l (p C) + w - f l u (p C) = d - C) :
    HasDerivAt p (-1 / (deriv (j l) (p C₀) - deriv (f l u) (p C₀))) C₀ := by
  have h₀ : p C₀ ∈ Ioo 0 1 := hroot.self_of_nhds.1
  let J := deriv (j l) (p C₀)
  let F := deriv (f l u) (p C₀)
  let P := deriv p C₀
  have hj : HasDerivAt (j l) J (p C₀) :=
    (j_hasDerivAt h₀.1.le).differentiableAt.hasDerivAt
  have hf : HasDerivAt (f l u) F (p C₀) :=
    (f_hasDerivAt hl hu h₀.2).differentiableAt.hasDerivAt
  have hp : HasDerivAt p P C₀ := (analyticAt_root hl hu hroot).differentiableAt.hasDerivAt
  have hleft : HasDerivAt (fun C => j l (p C) + w - f l u (p C)) ((J - F) * P) C₀ := by
    rw [sub_mul]
    exact ((hj.comp C₀ hp).add_const w).sub (hf.comp C₀ hp)
  have hright : HasDerivAt (fun C => d - C) (-1) C₀ := (hasDerivAt_id C₀).const_sub d
  have hdiff : (J - F) * P = -1 :=
    hleft.unique (hright.congr_of_eventuallyEq (hroot.mono fun _ h => h.2))
  have hgap : 0 < J - F := sub_pos.mpr ((f_deriv_neg hl hu h₀.2).trans
    (j_deriv_pos hl h₀.1.le))
  have hP : P = -1 / (J - F) := (eq_div_iff hgap.ne').2 (by simpa only [mul_comm] using hdiff)
  change HasDerivAt p (-1 / (J - F)) C₀
  rwa [← hP]

theorem capacityResponse_hasDerivAt {l u d w C₀ S : ℝ} {p : ℝ → ℝ}
    (hl : 0 < l) (hu : 0 < u)
    (hroot : ∀ᶠ C in 𝓝 C₀, p C ∈ Ioo 0 1 ∧ j l (p C) + w - f l u (p C) = d - C) :
    HasDerivAt (fun C => S + f l u (p C))
      (-(deriv (f l u) (p C₀)) / (deriv (j l) (p C₀) - deriv (f l u) (p C₀))) C₀ := by
  have h₀ : p C₀ ∈ Ioo 0 1 := hroot.self_of_nhds.1
  have hf : HasDerivAt (f l u) (deriv (f l u) (p C₀)) (p C₀) :=
    (f_hasDerivAt hl hu h₀.2).differentiableAt.hasDerivAt
  convert (hf.comp C₀ (root_hasDerivAt hl hu hroot)).const_add S using 1
  · rfl
  · ring

theorem capacityResponse_deriv_pos {l u d w C₀ S : ℝ} {p : ℝ → ℝ}
    (hl : 0 < l) (hu : 0 < u)
    (hroot : ∀ᶠ C in 𝓝 C₀, p C ∈ Ioo 0 1 ∧ j l (p C) + w - f l u (p C) = d - C) :
    0 < deriv (fun C => S + f l u (p C)) C₀ := by
  rw [(capacityResponse_hasDerivAt hl hu hroot).deriv]
  have h₀ : p C₀ ∈ Ioo 0 1 := hroot.self_of_nhds.1
  have hf := f_deriv_neg hl hu h₀.2
  exact div_pos (neg_pos.mpr hf) (sub_pos.mpr (hf.trans (j_deriv_pos hl h₀.1.le)))

end Networks.Exact
