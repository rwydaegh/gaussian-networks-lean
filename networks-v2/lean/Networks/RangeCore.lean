import Networks.Range
import Networks.ExactCalibration

/-! From the grid's uniform derivative estimate to an exact relay trial. -/

noncomputable section

namespace Networks.Range

open Filter Set
open scoped Topology

/-- The two asymptotics required of the untransformed interference sum. -/
structure CoreCurve (C₀ : ℝ) where
  C : ℕ → ℕ → ℝ → ℝ
  base : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
    |C h j 0 - C₀| ≤ ε * (1 / 2 : ℝ) ^ (6 * h)
  slope : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
    ∀ z ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (C h j) z ∧
      |deriv (C h j) z - (1 / 2 : ℝ) ^ (6 * h) / 6| ≤ ε * (1 / 2 : ℝ) ^ (6 * h)

namespace CoreCurve

variable {k : ℕ} {T C₀ K : ℝ} (c : CoreCurve C₀)

theorem top (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
      |c.C h j 1 - (C₀ + (1 / 2 : ℝ) ^ (6 * h) / 6)| ≤ ε * (1 / 2 : ℝ) ^ (6 * h) := by
  filter_upwards [c.base _ (half_pos hε), c.slope _ (half_pos hε)] with h hb hs
  intro j hj
  have hd := hs j hj
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (c.C h j) zero_lt_one
    (fun z hz => (hd z hz).1.continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).1.differentiableWithinAt)
  simp only [sub_zero, div_one] at he
  have he' := (hd x (Ioo_subset_Icc_self hx)).2
  rw [he] at he'
  obtain ⟨hl,hu⟩ := abs_le.mp he'
  obtain ⟨hl',hu'⟩ := abs_le.mp (hb j hj)
  rw [abs_le]
  constructor <;> linarith

theorem increasing :
    ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
      ContinuousOn (c.C h j) (Icc 0 1) ∧ StrictMonoOn (c.C h j) (Icc 0 1) := by
  filter_upwards [c.slope (1 / 12) (by norm_num)] with h hs
  intro j hj
  have hc : ContinuousOn (c.C h j) (Icc 0 1) :=
    fun z hz => (hs j hj z hz).1.continuousAt.continuousWithinAt
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc ?_⟩
  intro z hz
  have hl := (abs_le.mp (hs j hj z (interior_subset hz)).2).1
  linarith [show 0 < (1/2 : ℝ) ^ (6*h) by positivity]

theorem near {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
      ∀ z ∈ Icc (0 : ℝ) 1, |c.C h j z - C₀| < δ := by
  have hexp : Tendsto (fun h : ℕ => 6 * h) atTop atTop :=
    tendsto_atTop_mono (fun h => show h ≤ 6 * h by omega) tendsto_id
  have hp : Tendsto (fun h : ℕ => (1 / 2 : ℝ) ^ (6 * h)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp hexp
  filter_upwards [c.base 1 one_pos,c.top 1 one_pos,c.increasing,
    hp.eventually (gt_mem_nhds (half_pos hd))] with h hb ht hm hs
  intro j hj z hz
  have hm' := (hm j hj).2.monotoneOn
  have hl := hm' (left_mem_Icc.mpr zero_le_one) hz hz.1
  have hu := hm' hz (right_mem_Icc.mpr zero_le_one) hz.2
  obtain ⟨hl',_⟩ := abs_le.mp (hb j hj)
  obtain ⟨_,hu'⟩ := abs_le.mp (ht j hj)
  rw [abs_lt]
  constructor <;> linarith

variable (A : Exact.Calibration k T C₀ K)

private theorem at_center : |C₀ - C₀| < A.radius := by simpa using A.radius_pos

def trial : Trial where
  core := c.C
  response := A.U
  center := C₀
  slope := deriv A.U C₀
  deriv := (A.analyticAt_U (at_center A)).differentiableAt.hasDerivAt
  slope_pos := A.deriv_U_pos (at_center A)
  base := c.base
  top := c.top

theorem regular : (c.trial A).Regular := by
  have hc : ContinuousOn A.U (Ioo (C₀ - A.radius) (C₀ + A.radius)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply AnalyticAt.continuousAt (𝕜 := ℝ)
    apply A.analyticAt_U
    rw [abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  have hm : StrictMonoOn A.U (Ioo (C₀ - A.radius) (C₀ + A.radius)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc ?_
    intro x hx
    have hh := interior_subset hx
    apply A.deriv_U_pos
    rw [abs_lt]
    constructor <;> linarith [hh.1,hh.2]
  unfold Trial.Regular
  filter_upwards [c.increasing,c.near A.radius_pos] with h hi hn
  intro j _ hj
  have hmaps : MapsTo (c.C h j) (Icc 0 1) (Ioo (C₀ - A.radius) (C₀ + A.radius)) := by
    intro z hz
    obtain ⟨hl,hu⟩ := abs_lt.mp (hn j hj z hz)
    constructor <;> linarith
  obtain ⟨hcont,hinc⟩ := hi j hj
  refine ⟨continuousOn_const.add (hc.comp hcont hmaps),?_⟩
  intro x hx y hy hxy
  exact add_lt_add_right (hm (hmaps hx) (hmaps hy) (hinc hx hy hxy)) _

end CoreCurve
end Networks.Range

