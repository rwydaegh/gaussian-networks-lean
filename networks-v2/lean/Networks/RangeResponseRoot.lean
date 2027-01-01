import Networks.ExactCalibration
import Capacity.ChannelCode

/-! Strict rational tests for the value at a calibrated split. -/

noncomputable section

namespace Networks.Range.Response

open Capacity Exact Set
open scoped Topology

/-- A rational square-root coordinate in the interior of the physical interval. -/
def sample (q : QCode) : ℝ :=
  if 0 < (q.val : ℝ) then
    if (q.val : ℝ) < 1 then (q.val : ℝ) else 1 / 2
  else 1 / 2

theorem sample_mem (q : QCode) : sample q ∈ Ioo (0 : ℝ) 1 := by
  by_cases h₀ : 0 < (q.val : ℝ)
  · by_cases h₁ : (q.val : ℝ) < 1
    · rw [sample, ite_eq_left h₀, ite_eq_left h₁]
      exact ⟨h₀, h₁⟩
    · norm_num [sample, h₀, h₁, mem_Ioo]
  · norm_num [sample, h₀, mem_Ioo]

private theorem sample_ofRat {q : ℚ} (hq : (q : ℝ) ∈ Ioo 0 1) :
    sample (QCode.ofRat q) = (q : ℝ) := by
  simp only [sample, QCode.val_ofRat, ite_eq_left hq.1, ite_eq_left hq.2]

def power (x : ℝ) : ℝ := 1 - x ^ 2

theorem power_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : power x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le), sub_le_self _ (sq_nonneg _)⟩

private theorem power_lt {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hxy : x < y) : power y < power x := by
  have h := mul_pos (sub_pos.mpr hxy) (add_pos hx.1 hy.1)
  unfold power
  nlinarith only [h]

variable {k : ℕ} {T C₀ K : ℝ} (A : Calibration k T C₀ K)

/-- The input capacity that places the split at this coordinate. -/
def trialC (x : ℝ) : ℝ :=
  (k : ℝ) * D A.dg - (j A.l (power x) + D A.b - f A.l A.u (power x))

/-- The calibrated value at a trial coordinate. -/
def trialU (x : ℝ) : ℝ :=
  (k : ℝ) * k * (D A.e + D A.dg) + f A.l A.u (power x)

theorem f_power {x : ℝ} (hx : 0 ≤ x) :
    f A.l A.u (power x) =
      Real.log (1 + (A.l : ℝ)^2 + (A.u : ℝ)^2 + 2 * A.l * A.u * x) / 2 := by
  rw [f, power, sub_sub_cancel, Real.sqrt_sq hx]

private theorem trialC_mono : StrictMonoOn (trialC A) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hp := power_lt hx hy hxy
  have hj := j_strictMonoOn A.l_pos (power_mem hy) (power_mem hx) hp
  have hf := f_strictAntiOn A.l_pos A.u_pos (power_mem hy) (power_mem hx) hp
  unfold trialC
  linarith only [hj, hf]

private theorem trialU_mono : StrictMonoOn (trialU A) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact add_lt_add_right
    (f_strictAntiOn A.l_pos A.u_pos (power_mem hy) (power_mem hx) (power_lt hx hy hxy)) _

private theorem trialU_continuous : Continuous (trialU A) := by
  have hp : Continuous power := by unfold power; fun_prop
  exact ((f_continuous A.l_pos A.u_pos).comp hp).const_add _

private theorem exists_trial_root {C : ℝ} (hC : |C - C₀| < A.radius) :
    ∃ x ∈ Ioo (0 : ℝ) 1, trialC A x = C ∧ trialU A x = A.U C := by
  let x := Real.sqrt (1 - A.p C)
  have hp := A.power hC
  have hx₀ : 0 < x := Real.sqrt_pos.2 (sub_pos.mpr hp.2)
  have hsq : x ^ 2 = 1 - A.p C := Real.sq_sqrt (sub_nonneg.mpr hp.2.le)
  have hx₁ : x < 1 := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx₀.le zero_le_one)
    nlinarith only [hsq, hp.1, hm]
  have hxp : power x = A.p C := by rw [power, hsq, sub_sub_cancel]
  refine ⟨x, ⟨hx₀, hx₁⟩, ?_, ?_⟩
  · rw [trialC, hxp, (A.split hC).2.1, sub_sub_cancel]
  · rw [trialU, hxp, Calibration.U]

/-- A lower test uses a coordinate below the calibrated split coordinate. -/
theorem lower_iff {C r : ℝ} (hC : |C - C₀| < A.radius) :
    r < A.U C ↔ ∃ q : QCode, trialC A (sample q) < C ∧ r < trialU A (sample q) := by
  obtain ⟨x, hx, hc, hu⟩ := exists_trial_root A hC
  constructor
  · intro h
    rw [← hu] at h
    have hn : {y : ℝ | r < trialU A y} ∈ 𝓝 x :=
      (trialU_continuous A).continuousAt.eventually (lt_mem_nhds h)
    obtain ⟨l, u, hxu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn (max_lt hx.1 hxu.1)
    have hq : (q : ℝ) ∈ Ioo 0 1 := ⟨(le_max_left _ _).trans_lt hq₀, hq₁.trans hx.2⟩
    refine ⟨QCode.ofRat q, ?_⟩
    rw [sample_ofRat hq, ← hc]
    exact ⟨trialC_mono A hq hx hq₁,
      hsub ⟨(le_max_right _ _).trans_lt hq₀, hq₁.trans hxu.2⟩⟩
  · rintro ⟨q, hqC, hqU⟩
    rw [← hc] at hqC
    have hqx := ((trialC_mono A).lt_iff_lt (sample_mem q) hx).mp hqC
    rw [← hu]
    exact hqU.trans (trialU_mono A (sample_mem q) hx hqx)

/-- An upper test uses a coordinate above the calibrated split coordinate. -/
theorem upper_iff {C r : ℝ} (hC : |C - C₀| < A.radius) :
    A.U C < r ↔ ∃ q : QCode, C < trialC A (sample q) ∧ trialU A (sample q) < r := by
  obtain ⟨x, hx, hc, hu⟩ := exists_trial_root A hC
  constructor
  · intro h
    rw [← hu] at h
    have hn : {y : ℝ | trialU A y < r} ∈ 𝓝 x :=
      (trialU_continuous A).continuousAt.eventually (gt_mem_nhds h)
    obtain ⟨l, u, hxu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn (lt_min hx.2 hxu.2)
    have hq : (q : ℝ) ∈ Ioo 0 1 := ⟨hx.1.trans hq₀, hq₁.trans_le (min_le_left _ _)⟩
    refine ⟨QCode.ofRat q, ?_⟩
    rw [sample_ofRat hq, ← hc]
    exact ⟨trialC_mono A hx hq hq₀,
      hsub ⟨hxu.1.trans hq₀, hq₁.trans_le (min_le_right _ _)⟩⟩
  · rintro ⟨q, hqC, hqU⟩
    rw [← hc] at hqC
    have hxq := ((trialC_mono A).lt_iff_lt hx (sample_mem q)).mp hqC
    rw [← hu]
    exact (trialU_mono A hx (sample_mem q) hxq).trans hqU

end Networks.Range.Response
