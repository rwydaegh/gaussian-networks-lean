import Networks.RangeRound
import Networks.RangeBracket

/-! Scale separation for the dyadic Gaussian branch and the selected core. -/

noncomputable section

namespace Networks.Range

open Filter
open scoped Topology

/-- The extra scalar link uses the positive dyadic gain j / 2^(7h). -/
def branchRate (h j : ℕ) : ℝ :=
  Real.log (1 + ((j : ℝ) * (1 / 2 : ℝ) ^ (7 * h)) ^ 2) / 2

/-- Trial functions away from the top of a segment are only numerical
functions. No network at those other heights is required. -/
structure Trial where
  core : ℕ → ℕ → ℝ → ℝ
  response : ℝ → ℝ
  center : ℝ
  slope : ℝ
  deriv : HasDerivAt response slope center
  slope_pos : 0 < slope
  base : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
    |core h j 0 - center| ≤ ε * (1 / 2 : ℝ) ^ (6 * h)
  top : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
    |core h j 1 - (center + (1 / 2 : ℝ) ^ (6 * h) / 6)| ≤ ε * (1 / 2 : ℝ) ^ (6 * h)

def Trial.rate (t : Trial) (h j : ℕ) (z : ℝ) : ℝ :=
  branchRate h j + t.response (t.core h j z)

/-- The choice of j may use the target itself. For all sufficiently
large program lengths, one *positive* admissible numerator works. -/
theorem Trial.eventually_crosses (t : Trial) {A : ℝ} (ha : t.response t.center < A) :
    ∀ᶠ h : ℕ in atTop, ∃ j : ℕ, 0 < j ∧ j < 2 ^ (8 * h) ∧
      t.rate h j 0 < A ∧ A < t.rate h j 1 := by
  obtain ⟨κ,hκ,hbr⟩ := quantitativeBracket t.deriv t.slope_pos t.base t.top
  have hexp : Tendsto (fun h : ℕ => 6 * h) atTop atTop :=
    tendsto_atTop_mono (fun h => show h ≤ 6 * h by omega) tendsto_id
  have hp : Tendsto (fun h : ℕ => (1 / 2 : ℝ) ^ (6 * h)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp hexp
  have hm : Tendsto (fun h : ℕ => t.center + (1 / 2 : ℝ) ^ (6 * h) / 12)
      atTop (𝓝 t.center) := by
    simpa using (hp.div_const 12).const_add t.center
  have hc := t.deriv.continuousAt.tendsto.comp hm
  have hclose := (Metric.tendsto_nhds.mp hc) ((A - t.response t.center) / 2)
    (half_pos (sub_pos.mpr ha))
  filter_upwards [hclose, hbr, eventually_exists_round A _ κ ha hκ] with h hh hb hr
  rw [Real.dist_eq] at hh
  obtain ⟨j,hj,hj',he⟩ := hr _ hh
  obtain ⟨hb0,hb1⟩ := hb j hj'
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  simp only [Function.comp_apply] at hl hu
  refine ⟨j,hj,hj',?_⟩
  unfold Trial.rate branchRate
  constructor <;> linarith

end Networks.Range

