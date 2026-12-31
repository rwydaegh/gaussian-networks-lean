import Networks.RangeCore

/-!
# Price stability along the vertical segment

At fixed positive powers the derivative of the rate is half the rank
price. The price has a Lipschitz bound independent of those powers when
the two rank fractions stay away from zero.
-/

noncomputable section

namespace Networks.Range

open Filter Set
open scoped Topology

private theorem weighted_deriv {P x : ℝ} (hP : 0 < P) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y * Real.log (1 + P / y)) (phi (P / x)) x := by
  have hlog : 0 < 1 + P / x := by positivity
  have hf : HasDerivAt (fun y : ℝ => P / y) ((0 * x - P * 1) / x ^ 2) x := (hasDerivAt_const x P).div (hasDerivAt_id x) hx.ne'
  convert (hasDerivAt_id x).mul ((hf.const_add 1).log hlog.ne') using 1
  · rfl
  · simp only [phi, id_eq, one_mul, zero_mul, zero_sub, mul_one]
    field_simp [hx.ne', hlog.ne']
    ring

private theorem part_price_deriv {P x : ℝ} (hP : 0 < P) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => phi (P / y)) (-(P / (x + P)) ^ 2 / x) x := by
  have hlog : 0 < 1 + P / x := by positivity
  have hf : HasDerivAt (fun y : ℝ => P / y) ((0 * x - P * 1) / x ^ 2) x := (hasDerivAt_const x P).div (hasDerivAt_id x) hx.ne'
  convert (phi_hasDerivAt hlog).comp x hf using 1
  · rfl
  · field_simp
    ring

def fixedRate (P Q w : ℝ) : ℝ := nominalRate w (P / w) (Q / (1 - w))

def fixedPrice (P Q w : ℝ) : ℝ := nominalPrice (P / w) (Q / (1 - w))

theorem fixedRate_deriv {P Q w : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hw : 0 < w) (hw' : w < 1) :
    HasDerivAt (fixedRate P Q) (fixedPrice P Q w / 2) w := by
  have h := (weighted_deriv hQ (sub_pos.mpr hw')).comp w ((hasDerivAt_id w).const_sub 1)
  convert ((weighted_deriv hP hw).add h).div_const 2 using 1
  · rfl
  · simp [fixedPrice, nominalPrice, sub_eq_add_neg]

private theorem fixedPrice_deriv {P Q w : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hw : 0 < w) (hw' : w < 1) :
    HasDerivAt (fixedPrice P Q)
      (-(P / (w + P)) ^ 2 / w - (Q / (1 - w + Q)) ^ 2 / (1 - w)) w := by
  have h := (part_price_deriv hQ (sub_pos.mpr hw')).comp w ((hasDerivAt_id w).const_sub 1)
  convert (part_price_deriv hP hw).sub h using 1
  · rfl
  · ring

private theorem price_factor {P a x : ℝ} (hP : 0 < P) (ha : 0 < a) (hx : a ≤ x) :
    0 ≤ (P / (x + P)) ^ 2 / x ∧ (P / (x + P)) ^ 2 / x ≤ 1 / a := by
  have hx' := ha.trans_le hx
  refine ⟨by positivity,?_⟩
  have hle : P / (x + P) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact div_le_div₀ zero_le_one (pow_le_one₀ (by positivity) hle) ha hx

theorem fixedPrice_lipschitz {P Q a x y : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (ha : 0 < a) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 - a) :
    |fixedPrice P Q y - fixedPrice P Q x| ≤ (2 / a) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hd (w : ℝ) (hw : w ∈ Icc x y) :=
    fixedPrice_deriv hP hQ ((ha.trans_le hx).trans_le hw.1)
      (hw.2.trans_lt (hy.trans_lt (by linarith)))
  obtain ⟨w,hw,he⟩ := exists_deriv_eq_slope (fixedPrice P Q) hxy
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  rw [(hd w (Ioo_subset_Icc_self hw)).deriv] at he
  obtain ⟨hl,hu⟩ := price_factor hP ha (hx.trans hw.1.le)
  obtain ⟨hl',hu'⟩ := price_factor (x := 1 - w) hQ ha (by linarith [hw.2])
  rw [← div_le_iff₀ (sub_pos.mpr hxy), ← abs_of_pos (sub_pos.mpr hxy)]
  rw [← abs_div, ← he, neg_div, abs_le]
  constructor <;> linarith [show 2 / a = 1 / a + 1 / a by ring]

end Networks.Range

