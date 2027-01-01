import Capacity.ReplacementSplit

/-! A common Gaussian padding reduces the replacement to scalar Mehler
smoothing in whitened coordinates. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Matrix Letters.Channel
open scoped MatrixOrder

variable {n : ℕ}

local notation "Sq" => Matrix (Fin n) (Fin n) ℝ

/-- The extra covariance can be allocated from the unused Gaussian noise. -/
theorem padding_posSemidef {a : ℝ} (ha : 0 ≤ a)
    {R H : Sq} (hR : R ≤ (2 * a) • (1 : Sq))
    (hH : (1 / 2 : ℝ) • (1 : Sq) ≤ H) :
    ((4 * a) • H - R).PosSemidef := by
  apply Matrix.le_iff.mp
  apply hR.trans
  simpa only [smul_smul, show 4 * a * (1 / 2) = 2 * a by ring] using
    smul_le_smul_of_nonneg_left hH (show 0 ≤ 4 * a by positivity)

/-- The noise reserved for the last convolution is unchanged by the split. -/
theorem padding_add_remaining {a : ℝ} {R H : Sq} :
    (4 * a) • H - R + (1 - 4 * a) • H = H - R := by
  rw [sub_add_eq_add_sub, ← add_smul, add_sub_cancel, one_smul]

/-- Padding the small noise changes its Gaussian reference to a scalar multiple
of the final covariance. -/
theorem pad_gaussian {a : ℝ} (ha : 0 ≤ a) {R H : Sq} (hRp : R.PosSemidef)
    (hR : R ≤ (2 * a) • (1 : Sq)) (hH : (1 / 2 : ℝ) • (1 : Sq) ≤ H) :
    multivariateGaussian (0 : Space n) R ∗ multivariateGaussian 0 ((4 * a) • H - R) =
      multivariateGaussian 0 ((4 * a) • H) := by
  rw [Capacity.Replacement.gaussian_conv _ _ hRp (padding_posSemidef ha hR hH), add_sub_cancel]

/-- The two independent Gaussian portions reproduce the original common noise. -/
theorem padding_remaining_gaussian {a : ℝ} (ha : 0 ≤ a) (ha₁ : 4 * a ≤ 1) {R H : Sq}
    (hR : R ≤ (2 * a) • (1 : Sq)) (hHp : H.PosSemidef)
    (hH : (1 / 2 : ℝ) • (1 : Sq) ≤ H) :
    multivariateGaussian (0 : Space n) ((4 * a) • H - R) ∗
      multivariateGaussian 0 ((1 - 4 * a) • H) = multivariateGaussian 0 (H - R) := by
  rw [Capacity.Replacement.gaussian_conv _ _ (padding_posSemidef ha hR hH)
    (hHp.smul (sub_nonneg.mpr ha₁)), padding_add_remaining]

end Networks.HeatReplace
