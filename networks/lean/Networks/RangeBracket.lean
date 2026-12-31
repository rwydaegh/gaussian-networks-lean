import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace Networks.Range

open Filter
open scoped Topology

/-- Uniform endpoint asymptotics imply a strict bracket of order `2^(-6h)`
around the transformed midpoint. Only the derivative at the centre is needed. -/
theorem quantitativeBracket {U : ℝ → ℝ} {C₀ d : ℝ}
    (hU : HasDerivAt U d C₀) (hd : 0 < d) {C : ℕ → ℕ → ℝ → ℝ}
    (h0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
      |C h j 0 - C₀| ≤ ε * (1 / 2 : ℝ) ^ (6 * h))
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
      |C h j 1 - (C₀ + (1 / 2 : ℝ) ^ (6 * h) / 6)| ≤ ε * (1 / 2 : ℝ) ^ (6 * h)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
      U (C h j 0) < U (C₀ + (1 / 2 : ℝ) ^ (6 * h) / 12) - κ * (1 / 2 : ℝ) ^ (6 * h) ∧
      U (C₀ + (1 / 2 : ℝ) ^ (6 * h) / 12) + κ * (1 / 2 : ℝ) ^ (6 * h) < U (C h j 1) := by
  let t (h : ℕ) : ℝ := (1 / 2 : ℝ) ^ (6 * h)
  have tzero : Tendsto t atTop (𝓝 0) := by
    have hexponent : Tendsto (fun h : ℕ => 6 * h) atTop atTop :=
      tendsto_atTop_mono (fun h => show h ≤ 6 * h by omega) tendsto_id
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp hexponent
  have hd' : 0 < d / 96 := by positivity
  obtain ⟨δ, hδ, htaylor⟩ := Metric.eventually_nhds_iff_ball.mp (hU.isLittleO.bound hd')
  have hsmall : ∀ᶠ h : ℕ in atTop, t h < δ := tzero.eventually (Iio_mem_nhds hδ)
  refine ⟨d / 24, by positivity, ?_⟩
  filter_upwards [hsmall, h0 (1 / 96) (by norm_num), h1 (1 / 96) (by norm_num)]
    with h ht he0 he1
  intro j hj
  change U (C h j 0) < U (C₀ + t h / 12) - (d / 24) * t h ∧
    U (C₀ + t h / 12) + (d / 24) * t h < U (C h j 1)
  have htpos : 0 < t h := by dsimp [t]; positivity
  have he0' : |C h j 0 - C₀| ≤ 1 / 96 * t h := he0 j hj
  have he1' : |C h j 1 - (C₀ + t h / 6)| ≤ 1 / 96 * t h := he1 j hj
  have hnear0 : |C h j 0 - C₀| ≤ t h := by linarith
  have hnear1 : |C h j 1 - C₀| ≤ t h := by
    obtain ⟨hleft, hright⟩ := abs_le.mp he1'
    rw [abs_le]
    constructor <;> linarith
  have hnearMid : |(C₀ + t h / 12) - C₀| ≤ t h := by
    rw [abs_le]
    constructor <;> linarith
  have hlinear (x : ℝ) (hx : |x - C₀| ≤ t h) :
      |U x - U C₀ - (x - C₀) * d| ≤ (d / 96) * t h := by
    have hball : x ∈ Metric.ball C₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hx.trans_lt ht
    have hbound : |U x - U C₀ - (x - C₀) * d| ≤ (d / 96) * |x - C₀| := by
      simpa only [Real.norm_eq_abs, smul_eq_mul] using htaylor x hball
    exact hbound.trans (mul_le_mul_of_nonneg_left hx hd'.le)
  have hstep0 : (C h j 0 - C₀) * d ≤ (1 / 96 * t h) * d := by
    apply mul_le_mul_of_nonneg_right _ hd.le
    exact (le_abs_self _).trans he0'
  have hstep1 : (t h / 6 - 1 / 96 * t h) * d ≤ (C h j 1 - C₀) * d := by
    apply mul_le_mul_of_nonneg_right _ hd.le
    linarith [(abs_le.mp he1').1]
  have hscale : 0 < t h * d := mul_pos htpos hd
  obtain ⟨hmidLower, hmidUpper⟩ := abs_le.mp (hlinear _ hnearMid)
  constructor
  · have hend := (abs_le.mp (hlinear _ hnear0)).2
    linarith only [hend, hmidLower, hstep0, hscale]
  · have hend := (abs_le.mp (hlinear _ hnear1)).1
    linarith only [hend, hmidUpper, hstep1, hscale]

end Networks.Range
