import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Rounding the gain of the separate Gaussian link on the capacity grid. -/

namespace Networks.Range

open Filter
open scoped Topology

/-- For ordered nonnegative gains within one unit, the change in Gaussian
rate is at most the change in gain. -/
private theorem log_rate_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hstep : y - x ≤ 1) :
    0 ≤ Real.log (1 + y ^ 2) / 2 - Real.log (1 + x ^ 2) / 2 ∧
      Real.log (1 + y ^ 2) / 2 - Real.log (1 + x ^ 2) / 2 ≤ y - x := by
  have hx' : 0 < 1 + x ^ 2 := by positivity
  have hy' : 0 < 1 + y ^ 2 := by positivity
  have hsquares : 1 + x ^ 2 ≤ 1 + y ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + y by linarith)
    nlinarith
  refine ⟨by linarith [Real.log_le_log hx' hsquares], ?_⟩
  have hsum : 0 ≤ 2 * (1 + x ^ 2) - (x + y) := by
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hratio : (1 + y ^ 2) / (1 + x ^ 2) - 1 ≤ 2 * (y - x) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hx']
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hsum]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne'] at hlog
  linarith

/-- The dyadic gain mesh resolves the rate window uniformly over
offsets `R` close to a fixed `center < A`. -/
theorem eventually_exists_round (A center κ : ℝ) (hcenter : center < A) (hκ : 0 < κ) :
    ∀ᶠ h : ℕ in atTop, ∀ R : ℝ, |R - center| < (A - center) / 2 →
      ∃ j : ℕ, 0 < j ∧ j < 2 ^ (8 * h) ∧
        |Real.log (1 + ((j : ℝ) * (1 / 2 : ℝ) ^ (7 * h)) ^ 2) / 2 + R - A| <
          κ * (1 / 2 : ℝ) ^ (6 * h) := by
  let B := Real.sqrt (Real.exp (3 * (A - center)) - 1) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hpow : Tendsto (fun h : ℕ ↦ (1 / 2 : ℝ) ^ h) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ h : ℕ in atTop, (1 / 2 : ℝ) ^ h < min (1 / B) κ :=
    hpow.eventually (gt_mem_nhds (lt_min (by positivity) hκ))
  filter_upwards [hsmall] with h hh
  intro R hR
  obtain ⟨hRl, hRu⟩ := abs_lt.mp hR
  have hgap : 0 < A - R := by linarith
  have htarget : 1 < Real.exp (2 * (A - R)) := Real.one_lt_exp_iff.mpr (by positivity)
  let x := Real.sqrt (Real.exp (2 * (A - R)) - 1)
  have hx : 0 < x := Real.sqrt_pos.mpr (sub_pos.mpr htarget)
  have hxB : x ≤ B - 1 := by
    dsimp [B, x]
    rw [add_sub_cancel_right]
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1
  have hxlog : Real.log (1 + x ^ 2) / 2 = A - R := by
    dsimp [x]
    rw [Real.sq_sqrt (sub_nonneg.mpr htarget.le)]
    rw [show 1 + (Real.exp (2 * (A - R)) - 1) = Real.exp (2 * (A - R)) by ring,
      Real.log_exp]
    ring
  let d := (1 / 2 : ℝ) ^ (7 * h)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let j := ⌈x / d⌉₊
  let y := (j : ℝ) * d
  have hxy : x ≤ y := (div_le_iff₀ hd).mp (Nat.le_ceil (x / d))
  have hyx : y < x + d := by
    have hj := Nat.ceil_lt_add_one (div_nonneg hx.le hd.le)
    calc
      y < (x / d + 1) * d := mul_lt_mul_of_pos_right hj hd
      _ = x + d := by rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul]
  have hyB : y < B := by linarith
  refine ⟨j, Nat.ceil_pos.mpr (div_pos hx hd), ?_, ?_⟩
  · have hscale : y * (1 / 2 : ℝ) ^ h < 1 := calc
      y * (1 / 2 : ℝ) ^ h < B * (1 / 2 : ℝ) ^ h :=
        mul_lt_mul_of_pos_right hyB (by positivity)
      _ < 1 := by
        simpa [mul_comm] using (lt_div_iff₀ hB).mp (hh.trans_le (min_le_left _ _))
    have hscale' : (j : ℝ) * (1 / 2 : ℝ) ^ (8 * h) < 1 := by
      simpa only [y, d, mul_assoc, ← pow_add, show 7 * h + h = 8 * h by omega] using hscale
    have hunit : (2 : ℝ) ^ (8 * h) * (1 / 2 : ℝ) ^ (8 * h) = 1 := by
      rw [← mul_pow]
      norm_num
    have hj : (j : ℝ) < (2 : ℝ) ^ (8 * h) := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (1 / 2 : ℝ) ^ (8 * h) by positivity)
      rwa [hunit]
    exact_mod_cast hj
  · have hstep : y - x < d := by linarith
    obtain ⟨hnonneg, hrate⟩ := log_rate_sub_le hx.le hxy (hstep.le.trans hd1)
    change |Real.log (1 + y ^ 2) / 2 + R - A| < κ * (1 / 2 : ℝ) ^ (6 * h)
    rw [show Real.log (1 + y ^ 2) / 2 + R - A =
      Real.log (1 + y ^ 2) / 2 - Real.log (1 + x ^ 2) / 2 by rw [hxlog]; ring,
      abs_of_nonneg hnonneg]
    calc
      _ ≤ y - x := hrate
      _ < d := hstep
      _ = (1 / 2 : ℝ) ^ h * (1 / 2 : ℝ) ^ (6 * h) := by
        rw [← pow_add, show h + 6 * h = 7 * h by omega]
      _ < _ := mul_lt_mul_of_pos_right (hh.trans_le (min_le_right _ _)) (by positivity)

end Networks.Range
