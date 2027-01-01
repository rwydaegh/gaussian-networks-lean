import Networks.Slope
import Mathlib.Analysis.Convex.Deriv

/-! The scalar estimate in Lupin (19), after the matrix and incoming-edge bounds. -/

noncomputable section

namespace Networks.LupinScalar

open Set

/-- The extra contribution of the first word at fixed total energy `D`. -/
def G (r t Q κ α β D x : ℝ) : ℝ :=
  Real.log (1 + x / r) - Real.log (1 + x) - (α - β) * x -
    κ * t * x * (D - x) / ((r + x) * (r + t * Q))

/-- The priced scalar summand after removing the incoming-edge loss. -/
def score (r t Q κ α β D x : ℝ) : ℝ :=
  Real.log (1 + D) - β * D + G r t Q κ α β D x

private def slope (r t Q κ α β D x : ℝ) : ℝ :=
  1 / (r + x) - 1 / (1 + x) - (α - β) +
    κ * t / (r + t * Q) * (1 - r * (D + r) / (r + x) ^ 2)

private def curvature (r t Q κ D x : ℝ) : ℝ :=
  1 / (1 + x) ^ 2 - 1 / (r + x) ^ 2 +
    2 * κ * t * r * (D + r) / ((r + t * Q) * (r + x) ^ 3)

private theorem G_hasDerivAt {r t Q κ α β D x : ℝ} (hr : 0 < r)
    (hx : 0 ≤ x) (hQ : 0 < r + t * Q) :
    HasDerivAt (G r t Q κ α β D) (slope r t Q κ α β D x) x := by
  have h₁ : 0 < 1 + x / r := by positivity
  have h₂ : 0 < 1 + x := by positivity
  have h₃ : 0 < r + x := by positivity
  have hid := hasDerivAt_id x
  have hlog₁ := ((hid.div_const r).const_add 1).log h₁.ne'
  have hlog₂ := (hid.const_add 1).log h₂.ne'
  have hlinear := hid.const_mul (α - β)
  have hnum := ((hid.const_mul (κ * t)).mul (hid.const_sub D))
  have hden := (hid.const_add r).mul_const (r + t * Q)
  convert ((hlog₁.sub hlog₂).sub hlinear).sub
    (hnum.div hden (mul_ne_zero h₃.ne' hQ.ne')) using 1
  · rfl
  · simp only [slope, id_eq, Pi.mul_apply]
    field_simp [hr.ne', h₁.ne', h₂.ne', h₃.ne', hQ.ne']
    ring

private theorem slope_hasDerivAt {r t Q κ α β D x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hQ : 0 < r + t * Q) :
    HasDerivAt (slope r t Q κ α β D) (curvature r t Q κ D x) x := by
  have h₁ : 0 < 1 + x := by positivity
  have h₂ : 0 < r + x := by positivity
  have hid := hasDerivAt_id x
  have hleft := (hasDerivAt_const x (1 : ℝ)).div (hid.const_add r) h₂.ne'
  have hright := (hasDerivAt_const x (1 : ℝ)).div (hid.const_add 1) h₁.ne'
  have hrecip := (hasDerivAt_const x (r * (D + r))).div
    ((hid.const_add r).pow 2) (pow_ne_zero _ h₂.ne')
  have hlinear := (hleft.sub hright).sub (hasDerivAt_const x (α - β))
  convert hlinear.add ((hrecip.const_sub 1).const_mul (κ * t / (r + t * Q))) using 1
  · rfl
  · simp only [curvature, id_eq, Pi.pow_apply]
    field_simp [h₁.ne', h₂.ne', hQ.ne']
    ring

private theorem curvature_lower_of_margin {r t Q κ D x γ : ℝ}
    (ht : 0 < t) (hQ₀ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100)
    (hκ₀ : 99 / 100 ≤ κ) (hγ₀ : 0 ≤ γ)
    (hr₀ : 99 / 100 ≤ r) (hr₁ : r ≤ 1) (hr : r = 1 - γ * t)
    (hD₀ : 0 ≤ D) (hD₁ : D ≤ 21 / 20) (hx₀ : 0 ≤ x) (hx₁ : x ≤ D)
    (hgap : 4 / 5 ≤ 2 * (49 / 50) * (D + r) - 2 * γ) :
    t / 16 ≤ curvature r t Q κ D x := by
  have hrp : 0 < r := by linarith
  have h₁ : 0 < 1 + x := by positivity
  have h₂ : 0 < r + x := by positivity
  have hQ : 0 < r + t * Q := by linarith
  have hratio : (1 + r + 2 * x) * (r + x) / (1 + x) ^ 2 ≤ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos h₁)).2
    have hfirst : 1 + r + 2 * x ≤ 2 * (1 + x) := by linarith
    have hsecond : r + x ≤ 1 + x := by linarith
    have h := mul_le_mul hfirst hsecond h₂.le (by positivity : 0 ≤ 2 * (1 + x))
    nlinarith only [h]
  have hfrac : (49 / 50 : ℝ) ≤ κ * r / (r + t * Q) := by
    apply (le_div_iff₀ hQ).2
    have h := mul_le_mul_of_nonneg_right hκ₀ hrp.le
    linarith only [h, hr₀, hQ₁]
  have hmargin : 4 / 5 ≤ 2 * (κ * r / (r + t * Q) * (D + r)) -
      γ * ((1 + r + 2 * x) * (r + x) / (1 + x) ^ 2) := by
    have ha := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ D + r by linarith)
    have hb := mul_le_mul_of_nonneg_left hratio hγ₀
    linarith only [ha, hb, hgap]
  have hiden : curvature r t Q κ D x * (r + x) ^ 3 =
      t * (2 * (κ * r / (r + t * Q) * (D + r)) -
        γ * ((1 + r + 2 * x) * (r + x) / (1 + x) ^ 2)) := by
    have he : 1 - r = γ * t := by linarith only [hr]
    calc
      _ = -(1 - r) * ((1 + r + 2 * x) * (r + x) / (1 + x) ^ 2) +
          2 * κ * t * r * (D + r) / (r + t * Q) := by
            unfold curvature
            field_simp [h₁.ne', h₂.ne', hQ.ne']
            ring
      _ = _ := by rw [he]; ring
  have hbound : (r + x) ^ 3 ≤ 10 := by
    have hle : r + x ≤ 21 / 10 := by linarith
    have hp := pow_le_pow_left₀ h₂.le hle 3
    norm_num at hp
    linarith only [hp]
  have hfinal : (t / 16) * (r + x) ^ 3 ≤ curvature r t Q κ D x * (r + x) ^ 3 := by
    rw [hiden]
    have ha := mul_le_mul_of_nonneg_left hbound (show 0 ≤ t / 16 by positivity)
    have hb := mul_le_mul_of_nonneg_left hmargin ht.le
    linarith only [ha, hb, ht]
  exact le_of_mul_le_mul_right hfinal (pow_pos h₂ 3)

private theorem chord_of_margin {r t Q κ α β D x γ : ℝ}
    (ht : 0 < t) (hQ₀ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100)
    (hκ₀ : 99 / 100 ≤ κ) (hγ₀ : 0 ≤ γ)
    (hr₀ : 99 / 100 ≤ r) (hr₁ : r ≤ 1) (hr : r = 1 - γ * t)
    (hD : 0 < D) (hD₁ : D ≤ 21 / 20) (hx₀ : 0 ≤ x) (hx₁ : x ≤ D)
    (hgap : 4 / 5 ≤ 2 * (49 / 50) * (D + r) - 2 * γ) :
    G r t Q κ α β D x ≤ x / D * G r t Q κ α β D D - (t / 32) * x * (D - x) := by
  have hrp : 0 < r := by linarith
  have hQ : 0 < r + t * Q := by linarith
  let f := fun y : ℝ => G r t Q κ α β D y - (t / 32) * y ^ 2
  let df := fun y : ℝ => slope r t Q κ α β D y - (t / 16) * y
  have hf {y : ℝ} (hy : 0 ≤ y) : HasDerivAt f (df y) y := by
    convert (G_hasDerivAt hrp hy hQ).sub
      (((hasDerivAt_id y).pow 2).const_mul (t / 32)) using 1
    · rfl
    · simp only [df, id_eq]
      ring
  have hd {y : ℝ} (hy : 0 ≤ y) :
      HasDerivAt df (curvature r t Q κ D y - t / 16) y := by
    convert (slope_hasDerivAt (κ := κ) (D := D) (α := α) (β := β) hrp hy hQ).sub
      ((hasDerivAt_id y).const_mul (t / 16)) using 1
    · rfl
    · simp
  have hconv : ConvexOn ℝ (Icc 0 D) f := by
    apply convexOn_of_deriv2_nonneg (convex_Icc 0 D)
    · intro y hy
      exact (hf hy.1).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hf hy.1.le).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hlocal : deriv f =ᶠ[nhds y] df := by
        filter_upwards [Ioi_mem_nhds hy.1] with z hz
        exact (hf (show 0 ≤ z from le_of_lt hz)).deriv
      exact ((hd hy.1.le).congr_of_eventuallyEq hlocal).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hypos : 0 < y := hy.1
      have hlocal : deriv f =ᶠ[nhds y] df := by
        filter_upwards [Ioi_mem_nhds hypos] with z hz
        exact (hf (show 0 ≤ z from le_of_lt hz)).deriv
      change 0 ≤ deriv (deriv f) y
      rw [hlocal.deriv_eq, (hd hypos.le).deriv]
      exact sub_nonneg.mpr (curvature_lower_of_margin ht hQ₀ hQ₁ hκ₀ hγ₀ hr₀ hr₁ hr hD.le hD₁
        hypos.le hy.2.le hgap)
  have hratio₀ : 0 ≤ x / D := div_nonneg hx₀ hD.le
  have hratio₁ : x / D ≤ 1 := (div_le_one hD).2 hx₁
  have hterm : (1 - x / D) • (0 : ℝ) + (x / D) • D = x := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ _ hD.ne'
  have hc := hconv.2 (show (0 : ℝ) ∈ Icc 0 D from ⟨le_rfl, hD.le⟩)
    (show D ∈ Icc 0 D from ⟨hD.le, le_rfl⟩)
    (sub_nonneg.mpr hratio₁) hratio₀ (sub_add_cancel 1 (x / D))
  rw [hterm] at hc
  have hprod : x / D * D = x := div_mul_cancel₀ _ hD.ne'
  have hzero : f 0 = 0 := by simp [f, G]
  rw [hzero] at hc
  simp only [smul_eq_mul, mul_zero, zero_add] at hc
  change _ ≤ (x / D) * (G r t Q κ α β D D - t / 32 * D ^ 2) at hc
  change G r t Q κ α β D x - t / 32 * x ^ 2 ≤ _ at hc
  have hcalc : x / D * (t / 32 * D ^ 2) = t / 32 * x * D := calc
    _ = t / 32 * (x / D * D) * D := by ring
    _ = _ := by rw [hprod]
  rw [mul_sub, hcalc] at hc
  nlinarith only [hc]

/-- Strong chord bound on the window where the total energy is close to one. -/
theorem chord {r t Q κ α β D x γ : ℝ}
    (ht : 0 < t) (hQ₀ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100)
    (hκ₀ : 99 / 100 ≤ κ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 151 / 100)
    (hr₀ : 99 / 100 ≤ r) (hr₁ : r ≤ 1) (hr : r = 1 - γ * t)
    (hD₀ : 99 / 100 ≤ D) (hD₁ : D ≤ 21 / 20) (hx₀ : 0 ≤ x) (hx₁ : x ≤ D) :
    G r t Q κ α β D x ≤ x / D * G r t Q κ α β D D - (t / 32) * x * (D - x) :=
  chord_of_margin ht hQ₀ hQ₁ hκ₀ hγ₀ hr₀ hr₁ hr
    (by linarith only [hD₀]) hD₁ hx₀ hx₁ (by linarith only [hD₀, hr₀, hγ₁])

/-- The maximized single-log priced endpoint, expressed in the common readout notation. -/
theorem priced_log_le {r p D : ℝ} (hr : 0 < r) (hp : 0 < p) (hD : 0 ≤ D) :
    Real.log (1 + D / r) - p * D ≤ phi ((1 / p - r) / r) := by
  let c := 1 / p - r
  let a := 1 + D / r
  let b := 1 + c / r
  have ha : 0 < a := by dsimp [a]; positivity
  have hb_eq : b = 1 / (p * r) := by
    dsimp [b, c]
    field_simp [hp.ne', hr.ne']

    ring
  have hb : 0 < b := by rw [hb_eq]; positivity
  have hprice : (c / r) / b = p * c := by
    rw [hb_eq]
    field_simp [hp.ne', hr.ne']
  have hratio : a / b - 1 = p * (D - c) := by
    rw [hb_eq]
    dsimp [a, c]
    field_simp [hp.ne', hr.ne']

    ring
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', hratio] at h
  change Real.log a - p * D ≤ Real.log b - (c / r) / b
  rw [hprice]
  linarith only [h]

private theorem log_difference_bounds {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (1 - r) * x / (r + x) ≤ Real.log (1 + x / r) - Real.log (1 + x) ∧
      Real.log (1 + x / r) - Real.log (1 + x) ≤ (1 - r) * x / (r * (1 + x)) := by
  let a := 1 + x / r
  let b := 1 + x
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hs : 0 < r + x := by positivity
  have hu : a / b - 1 = (1 - r) * x / (r * (1 + x)) := by
    dsimp [a, b]
    field_simp [hr.ne', hb.ne']

    ring
  have hl : b / a - 1 = -((1 - r) * x / (r + x)) := by
    have he : a = (r + x) / r := by dsimp [a]; field_simp [hr.ne']
    rw [he]
    dsimp [b]
    field_simp [hr.ne', hs.ne']

    ring
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne', hu] at h₁
  rw [Real.log_div hb.ne' ha.ne', hl] at h₂
  exact ⟨by linarith only [h₂], h₁⟩

private theorem endpoint_small {r t Q κ α β D γ : ℝ}
    (ht : 0 < t) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 151 / 100)
    (hr₀ : 9999 / 10000 ≤ r) (hr₁ : r ≤ 1) (hr : r = 1 - γ * t)
    (hD₀ : 99 / 100 ≤ D) (hD₁ : D ≤ 101 / 100)
    (hp : |α - β - γ * t / 2| ≤ t / 1000) :
    -(t / 160) * D ≤ G r t Q κ α β D D ∧ G r t Q κ α β D D ≤ (t / 160) * D := by
  have hrp : 0 < r := by linarith
  have hD : 0 ≤ D := by linarith
  have hp₁ := (abs_le.mp hp).1
  have hp₂ := (abs_le.mp hp).2
  have he : 1 - r = γ * t := by linarith only [hr]
  obtain ⟨hl, hu⟩ := log_difference_bounds hrp hD
  rw [he] at hl hu
  have hden₀ : (497 / 1000 : ℝ) ≤ 1 / (r + D) := by
    apply (le_div_iff₀ (by positivity : 0 < r + D)).2
    linarith only [hr₁, hD₁]
  have hden₁ : 1 / (r * (1 + D)) ≤ (503 / 1000 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < r * (1 + D))).2
    have h := mul_le_mul_of_nonneg_right hr₀ (show 0 ≤ 1 + D by positivity)
    linarith only [h, hD₀]
  have ha := mul_le_mul_of_nonneg_left hden₀ (show 0 ≤ γ * t * D by positivity)
  have hb := mul_le_mul_of_nonneg_left hden₁ (show 0 ≤ γ * t * D by positivity)
  have hγ := mul_le_mul_of_nonneg_right hγ₁ ht.le
  have hu' : Real.log (1 + D / r) - Real.log (1 + D) - (α - β) * D ≤
      t / 160 * D := by
    have haux : γ * t * (503 / 1000) - (α - β) ≤ t / 160 :=
      by linarith only [hγ, hp₁, ht]
    have hm := mul_le_mul_of_nonneg_right haux hD
    have hb' : γ * t * D / (r * (1 + D)) ≤ γ * t * D * (503 / 1000) := by
      simpa only [div_eq_mul_inv, one_mul] using hb
    linarith only [hu.trans hb', hm]
  have hl' : -(t / 160) * D ≤
      Real.log (1 + D / r) - Real.log (1 + D) - (α - β) * D := by
    have haux : -(t / 160) ≤ γ * t * (497 / 1000) - (α - β) :=
      by linarith only [hγ, hp₂, ht]
    have hm := mul_le_mul_of_nonneg_right haux hD
    have ha' : γ * t * D * (497 / 1000) ≤ γ * t * D / (r + D) := by
      simpa only [div_eq_mul_inv, one_mul] using ha
    linarith only [ha'.trans hl, hm]
  simpa [G] using And.intro hl' hu'

private theorem base_gap {D : ℝ} (hD₀ : 0 ≤ D) (hD₁ : D ≤ 21 / 20) :
    Real.log (1 + D) - D / 2 ≤ phi 1 - (D - 1) ^ 2 / 18 := by
  let u := (1 + D) / 2
  let v := (1 + u) / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have h₂ := Real.log_le_sub_one_of_pos hv
  rw [Real.log_div hu.ne' hv.ne'] at h₁
  have he : u / v - 1 + (v - 1) = u - 1 - (u - 1) ^ 2 / (4 * v) := by
    dsimp [v]
    field_simp [show 1 + u ≠ 0 by positivity]

    ring
  have hs : (D - 1) ^ 2 / 18 ≤ (u - 1) ^ 2 / (4 * v) := by
    have hv₁ : 4 * v ≤ 9 / 2 := by dsimp [v, u]; linarith only [hD₁]
    have hsq : (u - 1) ^ 2 = (D - 1) ^ 2 / 4 := by dsimp [u]; ring
    rw [hsq]
    apply (le_div_iff₀ (by positivity : 0 < 4 * v)).2
    have h := mul_le_mul_of_nonneg_left hv₁ (show 0 ≤ (D - 1) ^ 2 / 18 by positivity)
    linarith only [h]
  have hlog := add_le_add h₁ h₂
  rw [he] at hlog
  rw [phi]
  have hlogu : Real.log u = Real.log (1 + D) - Real.log 2 := by
    dsimp [u]
    exact Real.log_div (by positivity) (by norm_num)
  rw [sub_add_cancel, hlogu] at hlog
  dsimp [u] at hlog
  linarith only [hlog, hs]

/-- The two endpoint bounds with a uniform charge for dormant energy.
The numerical windows follow from the fixed-constant price estimates in Lupin as `t` decreases. -/
theorem dormant_le {r t Q κ α β D x γ : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1 / 1000000)
    (hQ₀ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100)
    (hκ₀ : 99 / 100 ≤ κ) (_hκ₁ : κ ≤ 1)
    (hγ₀ : 149 / 100 ≤ γ) (hγ₁ : γ ≤ 151 / 100)
    (hr : r = 1 - γ * t)
    (hβ : |β - 1 / 2| ≤ 1 / 1000000)
    (hp : |α - β - γ * t / 2| ≤ t / 1000)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ D) (hD₁ : D ≤ 21 / 20) :
    score r t Q κ α β D x ≤ if x < 1 / 2 then phi (1 / β - 1) - (t / 128) * x
      else phi ((1 / α - r) / r) - (t / 128) * (D - x) := by
  have hγ : 0 ≤ γ := by linarith
  have hκ : 0 ≤ κ := by linarith
  have hD := hx₀.trans hx₁
  have hb₀ := (abs_le.mp hβ).1
  have hb₁ := (abs_le.mp hβ).2
  have hp₀ := (abs_le.mp hp).1
  have hp₁ := (abs_le.mp hp).2
  have hγt₀ := mul_le_mul_of_nonneg_right hγ₀ ht.le
  have hγt₁ := mul_le_mul_of_nonneg_right hγ₁ ht.le
  have hr₀ : 9999 / 10000 ≤ r := by linarith only [hr, hγt₁, ht₁]
  have hr₁ : r ≤ 1 := by linarith only [hr, hγt₀, ht]
  have hrp : 0 < r := by linarith
  have hQ : 0 < r + t * Q := by linarith
  have hprice₀ : 0 ≤ α - β := by linarith only [hp₀, hγt₀, ht]
  have hprice₁ : α - β ≤ t := by linarith only [hp₁, hγt₁, ht]
  have hβp : 0 < β := by linarith only [hb₀]
  have hαp : 0 < α := by linarith only [hprice₀, hβp]
  have hIdle (d : ℝ) (hd : 0 ≤ d) :
      Real.log (1 + d) - β * d ≤ phi (1 / β - 1) := by
    simpa using priced_log_le (r := 1) (by norm_num) hβp hd
  have hActive (d : ℝ) (hd : 0 ≤ d) :
      Real.log (1 + d / r) - α * d ≤ phi ((1 / α - r) / r) :=
    priced_log_le hrp hαp hd
  by_cases hnear : 99 / 100 ≤ D ∧ D ≤ 101 / 100
  · have hDp : 0 < D := by linarith only [hnear.1]
    have hchord := chord ht hQ₀ hQ₁ hκ₀ hγ hγ₁ (by linarith only [hr₀]) hr₁ hr
      hnear.1 hD₁ hx₀ hx₁ (α := α) (β := β)
    obtain ⟨hEnd₀, hEnd₁⟩ := endpoint_small ht hγ hγ₁ hr₀ hr₁ hr hnear.1 hnear.2 hp
      (Q := Q) (κ := κ)
    have hEq : G r t Q κ α β D D =
        Real.log (1 + D / r) - Real.log (1 + D) - (α - β) * D := by simp [G]
    have hprod : x / D * D = x := div_mul_cancel₀ _ hDp.ne'
    change Real.log (1 + D) - β * D + G r t Q κ α β D x ≤ _
    split_ifs with h
    · have hEnd := mul_le_mul_of_nonneg_left hEnd₁ (div_nonneg hx₀ hDp.le)
      have hcalc : x / D * (t / 160 * D) = (t / 160) * x := by
        rw [mul_left_comm, hprod]
      rw [hcalc] at hEnd
      have hm := mul_le_mul_of_nonneg_left (show 49 / 100 ≤ D - x by linarith only [hnear.1, h])
        (show 0 ≤ t / 32 * x by positivity)
      linarith only [hchord, hEnd, hm, hIdle D hD, show 0 ≤ t * x by positivity]
    · have hmul := mul_le_mul_of_nonneg_left hEnd₀ (div_nonneg (sub_nonneg.mpr hx₁) hDp.le)
      have hcalc : (D - x) / D * (-(t / 160) * D) = -(t / 160) * (D - x) := by
        rw [mul_left_comm, div_mul_cancel₀ _ hDp.ne']
      rw [hcalc] at hmul
      have hcoeff : (D - x) / D = 1 - x / D := by
        rw [sub_div, div_self hDp.ne']
      rw [hcoeff] at hmul
      rw [sub_mul, one_mul] at hmul
      have hm := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ x by linarith only [h])
        (show 0 ≤ t / 32 * (D - x) by positivity)
      have hend : Real.log (1 + D) - β * D + G r t Q κ α β D D ≤
          phi ((1 / α - r) / r) := by
        rw [hEq]
        linarith only [hActive D hD]
      linarith only [hchord, hmul, hm, hend, show 0 ≤ t * (D - x) by positivity]
  · have hsq : 1 / 10000 ≤ (D - 1) ^ 2 := by
      push Not at hnear
      by_cases h₀ : D < 99 / 100
      · have h := pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) / 100 by norm_num)
          (show (1 : ℝ) / 100 ≤ 1 - D by linarith only [h₀]) 2
        nlinarith only [h]
      · have h₁ := hnear (le_of_not_gt h₀)
        have h := pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) / 100 by norm_num)
          (show (1 : ℝ) / 100 ≤ D - 1 by linarith only [h₁]) 2
        nlinarith only [h]
    have hgap := base_gap hD hD₁
    have hn : 0 ≤ κ * t * x * (D - x) / ((r + x) * (r + t * Q)) := by positivity
    have hlin : 0 ≤ (α - β) * x := mul_nonneg hprice₀ hx₀
    have hperturb : G r t Q κ α β D x ≤ 2 * t := by
      have h := (log_difference_bounds hrp hx₀).2
      have he : 1 - r = γ * t := by linarith only [hr]
      rw [he] at h
      have hrat : γ * t * x / (r * (1 + x)) ≤ 2 * t := by
        apply (div_le_iff₀ (by positivity : 0 < r * (1 + x))).2
        have h₁ := mul_le_mul_of_nonneg_right hγ₁ hx₀
        have h₂ := mul_le_mul_of_nonneg_right hr₀ (show 0 ≤ 1 + x by positivity)
        have hcalc : γ * x ≤ 2 * r * (1 + x) := by
          linarith only [h₁, h₂, hx₀]
        have hm := mul_le_mul_of_nonneg_right hcalc ht.le
        nlinarith only [hm]
      unfold G
      linarith only [h, hrat, hn, hlin]
    have hβerr : (1 / 2 - β) * D ≤ 11 / 10000000 := by
      have h₁ := mul_le_mul_of_nonneg_right (show 1 / 2 - β ≤ 1 / 1000000 by linarith only [hb₀]) hD
      linarith only [h₁, hD₁]
    have hUpper : score r t Q κ α β D x ≤ phi 1 - 1 / 180000 + 2 * t + 11 / 10000000 := by
      unfold score
      linarith only [hgap, hsq, hperturb, hβerr]
    have hidle : phi 1 - 1 / 1000000 ≤ phi (1 / β - 1) := by
      have h := hIdle 1 zero_le_one
      simp only [phi, one_add_one_eq_two, mul_one] at h ⊢
      linarith only [h, hb₁]
    have hactive : phi 1 - 2 / 1000000 ≤ phi ((1 / α - r) / r) := by
      have h := hActive 1 zero_le_one
      have hlog := (log_difference_bounds hrp (show (0 : ℝ) ≤ 1 by norm_num)).1
      have hlog₀ : 0 ≤ (1 - r) * 1 / (r + 1) := by positivity
      have he : phi 1 = Real.log 2 - 1 / 2 := by norm_num [phi]
      rw [he]
      norm_num only [one_add_one_eq_two, mul_one] at h hlog hlog₀
      linarith only [h, hlog, hlog₀, hb₁, hprice₁, ht₁]
    have htx : t / 128 * x ≤ 1 / 100000000 := by
      have h := mul_le_mul_of_nonneg_left (hx₁.trans hD₁) (show 0 ≤ t / 128 by positivity)
      linarith only [h, ht₁]
    have hty : t / 128 * (D - x) ≤ 1 / 100000000 := by
      have h := mul_le_mul_of_nonneg_left (show D - x ≤ 21 / 20 by linarith only [hx₀, hD₁])
        (show 0 ≤ t / 128 by positivity)
      linarith only [h, ht₁]
    split_ifs
    · linarith only [hUpper, hidle, ht₁, htx]
    · linarith only [hUpper, hactive, ht₁, hty]

section SmallSignal

/-- Curvature chord for the draft's covariance cap `q = .10`.
The smaller noise perturbation gives the margin throughout the triangle. -/
theorem draft_chord {r t Q κ α β D x γ : ℝ}
    (ht : 0 < t) (hQ₀ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100)
    (hκ : 99 / 100 ≤ κ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 51 / 100)
    (hr₀ : 99 / 100 ≤ r) (hr₁ : r ≤ 1) (hr : r = 1 - γ * t)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ D) (hD₁ : D ≤ 1 / 10) :
    G r t Q κ α β D x ≤ x / D * G r t Q κ α β D D - (t / 32) * x * (D - x) := by
  have hD₀ := hx₀.trans hx₁
  rcases hD₀.eq_or_lt with hD | hD
  · have hx : x = 0 := by linarith only [hD, hx₀, hx₁]
    simp [← hD, hx, G]
  · exact chord_of_margin ht hQ₀ hQ₁ hκ hγ₀ hr₀ hr₁ hr hD
      (by linarith only [hD₁]) hx₀ hx₁ (by linarith only [hD₀, hr₀, hγ₁])

/-- Quadratic contact bound for the priced log endpoint in the small-signal draft. -/
theorem draft_contact {r c D : ℝ} (hr : 99 / 100 ≤ r) (hr₁ : r ≤ 1)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1 / 10) (hD : 0 ≤ D) (hD₁ : D ≤ 1 / 10) :
    Real.log (1 + D / r) - D / (r + c) ≤ phi (c / r) - (D - c) ^ 2 / 16 := by
  have hrp : 0 < r := by linarith only [hr]
  have hrc : 0 < r + c := by positivity
  have hrD : 0 < r + D := by positivity
  let u := (r + D) / (r + c)
  let v := (1 + u) / 2
  have hu : 0 < u := div_pos hrD hrc
  have hv : 0 < v := by dsimp [v]; positivity
  have hu₁ : u ≤ 5 / 4 := by
    exact (div_le_iff₀ hrc).2 (by linarith only [hr, hc, hD₁])
  have hv₁ : 4 * v ≤ 9 / 2 := by dsimp only [v]; linarith only [hu₁]
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have h₂ := Real.log_le_sub_one_of_pos hv
  rw [Real.log_div hu.ne' hv.ne'] at h₁
  have huv : u / v - 1 + (v - 1) = u - 1 - (u - 1) ^ 2 / (4 * v) := by
    dsimp [v]
    field_simp [show 1 + u ≠ 0 by positivity]
    ring
  have hlog := add_le_add h₁ h₂
  rw [sub_add_cancel, huv] at hlog
  have hu_eq : u - 1 = (D - c) / (r + c) := by
    dsimp only [u]
    field_simp [hrc.ne']
    ring
  have hsq : (D - c) ^ 2 / 16 ≤ (u - 1) ^ 2 / (4 * v) := by
    have hrsq : (r + c) ^ 2 ≤ 2 := by
      have h := pow_le_pow_left₀ hrc.le (show r + c ≤ 11 / 10 by linarith only [hr₁, hc₁]) 2
      norm_num at h
      linarith only [h]
    have hden : 4 * v * (r + c) ^ 2 ≤ 16 := by
      have h := mul_le_mul hv₁ hrsq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 9 / 2)
      linarith only [h]
    rw [hu_eq, div_pow, div_div]
    apply (le_div_iff₀ (by positivity : 0 < (r + c) ^ 2 * (4 * v))).2
    have h := mul_le_mul_of_nonneg_left hden (show 0 ≤ (D - c) ^ 2 / 16 by positivity)
    linarith only [h]
  have hlog_eq : Real.log u = Real.log (1 + D / r) - Real.log (1 + c / r) := by
    have he : u = (1 + D / r) / (1 + c / r) := by
      dsimp only [u]
      field_simp [hrp.ne', hrc.ne', show 1 + c / r ≠ 0 by positivity]
    rw [he, Real.log_div (by positivity) (by positivity)]
  have hp_eq : (c / r) / (1 + c / r) = c / (r + c) := by
    field_simp [hrp.ne', hrc.ne', show 1 + c / r ≠ 0 by positivity]
  have hu_lin : u - 1 = D / (r + c) - c / (r + c) := by rw [hu_eq, sub_div]
  rw [hlog_eq] at hlog
  rw [phi, hp_eq]
  linarith only [hlog, hsq, hu_lin]

/-- Draft weighted contact bound, with two quadratic losses and the mixed-product loss. -/
theorem draft_mixture_le {r t Q κ c z D x γ : ℝ}
    (ht : 0 < t) (hQ₀ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100)
    (hκ : 99 / 100 ≤ κ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 51 / 100)
    (hr₀ : 99 / 100 ≤ r) (hr₁ : r ≤ 1) (hr : r = 1 - γ * t)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1 / 10) (hz : 0 ≤ z) (hz₁ : z ≤ 1 / 10)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ D) (hD₁ : D ≤ 1 / 10) :
    let p := x / D
    score r t Q κ (1 / (r + c)) (1 / (1 + z)) D x ≤
      (1-p)*phi z + p*phi (c/r) -
        ((1-p)*((D-z)^2/16) + p*((D-c)^2/16) + (t/32)*x*(D-x)) := by
  let α := 1 / (r + c)
  let β := 1 / (1 + z)
  let p := x / D
  have hD₀ := hx₀.trans hx₁
  have hp₀ : 0 ≤ p := div_nonneg hx₀ hD₀
  have hp₁ : p ≤ 1 := by
    by_cases h : D = 0
    · simp [p, h]
    · exact (div_le_one (lt_of_le_of_ne hD₀ (Ne.symm h))).2 hx₁
  have h := draft_chord (α := α) (β := β) ht hQ₀ hQ₁ hκ hγ₀ hγ₁ hr₀ hr₁ hr hx₀ hx₁ hD₁
  have hEnd : Real.log (1 + D / r) - α * D = Real.log (1 + D) - β * D + G r t Q κ α β D D := by
    simp only [G, sub_self, mul_zero, zero_div, sub_zero]
    ring
  have hi := draft_contact (r := 1) (by norm_num) le_rfl hz hz₁ hD₀ hD₁
  have hi' : Real.log (1 + D) - β * D ≤ phi z - (D - z) ^ 2 / 16 := by
    simpa only [β, div_one, one_div, div_eq_mul_inv, mul_comm D, inv_one, mul_one, one_mul] using hi
  have ha := draft_contact hr₀ hr₁ hc hc₁ hD₀ hD₁
  have ha' : Real.log (1 + D / r) - α * D ≤ phi (c/r) - (D - c) ^ 2 / 16 := by
    simpa only [α, one_div, div_eq_mul_inv, mul_comm D, inv_one, mul_one, one_mul] using ha
  have hiw := mul_le_mul_of_nonneg_left hi' (sub_nonneg.mpr hp₁)
  have haw := mul_le_mul_of_nonneg_left ha' hp₀
  rw [hEnd] at haw
  change Real.log (1 + D) - β * D + G r t Q κ α β D x ≤
    (1-p)*phi z + p*phi (c/r) -
      ((1-p)*((D-z)^2/16) + p*((D-c)^2/16) + (t/32)*x*(D-x))
  change G r t Q κ α β D x ≤ p * G r t Q κ α β D D - (t / 32) * x * (D - x) at h
  linarith only [h, hiw, haw]

/-- The draft's threshold rounding at `T/2`. The two bounds on the contact
rewards are the price difference needed for this step. -/
theorem draft_rounding {t T c z D x a b scoreValue : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ 1 / 1000000) (hT : 0 < T) (hc : 7 / 8 * T ≤ c) (hz : 7 / 8 * T ≤ z)
    (hgap : |a - b| ≤ 4 * t ^ 2 * T ^ 2)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ D)
    (hscore : let p := x / D
      scoreValue ≤ (1-p)*b + p*a -
        ((1-p)*((D-z)^2/16) + p*((D-c)^2/16) + (t/32)*x*(D-x))) :
    scoreValue ≤ if x < T / 2 then b - (t / 256) * (x * (D - x) + T * x)
      else a - (t / 256) * (x * (D - x) + T * (D - x)) := by
  let p := x / D
  let y := D - x
  let w := (1-p)*((D-z)^2/16) + p*((D-c)^2/16)
  have hy : 0 ≤ y := sub_nonneg.mpr hx₁
  have hD₀ := hx₀.trans hx₁
  have hp₀ : 0 ≤ p := div_nonneg hx₀ hD₀
  have hp₁ : p ≤ 1 := by
    by_cases h : D = 0
    · simp [p, h]
    · exact (div_le_one (lt_of_le_of_ne hD₀ (Ne.symm h))).2 hx₁
  have hpx : p * D = x := by
    by_cases h : D = 0
    · have hx : x = 0 := by linarith only [h, hx₀, hx₁]
      simp [p, h, hx]
    · exact div_mul_cancel₀ _ h
  have hpy : (1 - p) * D = y := by dsimp only [y]; rw [sub_mul, one_mul, hpx]
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hbias₀ : (1-p)*b + p*a ≤ b + (4*t^2*T^2)*p := by
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp hgap).2 hp₀
    linarith only [hh]
  have hbias₁ : (1-p)*b + p*a ≤ a + (4*t^2*T^2)*(1-p) := by
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp hgap).1 (sub_nonneg.mpr hp₁)
    linarith only [hh]
  have hpay {m d f : ℝ} (hm : 0 ≤ m) (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
      (hDm : f * D = m) (hprod : x * y = d * m) (hd : T / 4 ≤ d ∨ D < 3 * T / 4) :
      (4*t^2*T^2)*f + (t/256)*(x*y + T*m) ≤ w + (t/32)*x*y := by
    by_cases hlarge : 3 * T / 4 ≤ D
    · have hd₀ := hd.resolve_right (not_lt.mpr hlarge)
      have hdTm := mul_le_mul_of_nonneg_right hd₀ hm
      rw [← hprod] at hdTm
      have hfm := mul_le_mul_of_nonneg_left hlarge hf₀
      rw [hDm] at hfm
      have hweight := mul_le_mul_of_nonneg_right hfm
        (show 0 ≤ 4 * t ^ 2 * T by positivity)
      have htcoef : 4 * t ^ 2 ≤ t / 1000 := by
        have hh := mul_le_mul_of_nonneg_right ht₁ ht.le
        nlinarith only [hh, ht]
      have hweight' := mul_le_mul_of_nonneg_right htcoef (show 0 ≤ T * m by positivity)
      have hcoeff := mul_le_mul_of_nonneg_left hdTm (show 0 ≤ t by positivity)
      linarith only [hweight, hweight', hcoeff, hw, show 0 ≤ t*x*y by positivity]
    · have hsmall := lt_of_not_ge hlarge
      have hDz : T / 8 ≤ z - D := by linarith only [hsmall, hz]
      have hDc : T / 8 ≤ c - D := by linarith only [hsmall, hc]
      have hzsq := pow_le_pow_left₀ (show 0 ≤ T / 8 by positivity) hDz 2
      have hcsq := pow_le_pow_left₀ (show 0 ≤ T / 8 by positivity) hDc 2
      have hwsq : T ^ 2 / 1024 ≤ w := by
        have hz' : T ^ 2 / 1024 ≤ (D - z) ^ 2 / 16 := by nlinarith only [hzsq]
        have hc' : T ^ 2 / 1024 ≤ (D - c) ^ 2 / 16 := by nlinarith only [hcsq]
        have hz'' := mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hp₁)
        have hc'' := mul_le_mul_of_nonneg_left hc' hp₀
        dsimp only [w]
        linarith only [hz'', hc'']
      have hmD : m ≤ D := by
        have h := mul_le_mul_of_nonneg_right hf₁ hD₀
        rw [hDm, one_mul] at h
        exact h
      have hb := mul_le_mul_of_nonneg_left hf₁ (show 0 ≤ 4 * t ^ 2 * T ^ 2 by positivity)
      have hmx := mul_le_mul_of_nonneg_left (show m ≤ T by linarith only [hmD, hsmall, hT])
        (show 0 ≤ t / 256 * T by positivity)
      have hcoef : 4 * t ^ 2 + t / 256 ≤ 1 / 1024 := by
        have hh := mul_le_mul_of_nonneg_right ht₁ ht.le
        nlinarith only [hh, ht₁]
      have hco := mul_le_mul_of_nonneg_right hcoef (sq_nonneg T)
      linarith only [hwsq, hb, hmx, hco, show 0 ≤ t*x*y by positivity]
  change scoreValue ≤ (1-p)*b + p*a - (w + (t/32)*x*y) at hscore
  change scoreValue ≤ if x < T / 2 then b - (t / 256) * (x * y + T * x)
      else a - (t / 256) * (x * y + T * y)
  split_ifs with h
  · have hp := hpay hx₀ hp₀ hp₁ hpx (mul_comm x y)
      (by by_cases hD : 3 * T / 4 ≤ D
          · left; dsimp only [y]; linarith only [h, hD]
          · exact Or.inr (lt_of_not_ge hD))
    linarith only [hscore, hbias₀, hp]
  · have hp := hpay hy (sub_nonneg.mpr hp₁) (by linarith only [hp₀]) hpy rfl
      (Or.inl (by linarith only [h, hT]))
    linarith only [hscore, hbias₁, hp]

private theorem phi_diff_le {a b T t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : 0 < T) (hbT : b ≤ 2 * T) (hab : b - a ≤ 2 * (t ^ 2 * T)) :
    phi b - phi a ≤ 4 * t ^ 2 * T ^ 2 := by
  have ha' : 0 < 1 + a := by positivity
  have hb' : 0 < 1 + b := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne'] at h
  have he : (1 + b) / (1 + a) - 1 - b / (1 + b) + a / (1 + a) =
      (b * (b - a)) / ((1 + a) * (1 + b)) := by
    field_simp [ha'.ne', hb'.ne']
    ring
  have hc : phi b - phi a ≤ (1 + b) / (1 + a) - 1 - b / (1 + b) + a / (1 + a) := by
    unfold phi
    linarith only [h]
  rw [he] at hc
  by_cases hab₀ : a ≤ b
  · have hdiv : b * (b - a) / ((1 + a) * (1 + b)) ≤ b * (b - a) := by
      apply (div_le_iff₀ (mul_pos ha' hb')).2
      have hm : 1 ≤ (1 + a) * (1 + b) :=
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ _ := mul_le_mul (by linarith only [ha]) (by linarith only [hb]) zero_le_one ha'.le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm
        (show 0 ≤ b * (b - a) by positivity)
    have hprod := mul_le_mul hbT hab (sub_nonneg.mpr hab₀) (show 0 ≤ 2 * T by positivity)
    linarith only [hc, hdiv, hprod]
  · have hn := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hb (by linarith only [hab₀] : b - a ≤ 0))
      (mul_nonneg ha'.le hb'.le)
    linarith only [hc, hn, show 0 ≤ 4 * t ^ 2 * T ^ 2 by positivity]

/-- The two small-signal contacts give the fully rounded scalar bound
used for the mixed-product and dormant-energy losses in the draft. -/
theorem draft_dormant_le {r t Q κ c z T D x γ : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1 / 1000000)
    (hQ₀ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100)
    (hκ : 99 / 100 ≤ κ) (hγ₀ : 49 / 100 ≤ γ) (hγ₁ : γ ≤ 51 / 100)
    (hr : r = 1 - γ * t)
    (hT : 0 < T) (hT₁ : T ≤ 1 / 100)
    (hcT : |c / r - T| ≤ t ^ 2 * T) (hzT : |z - T| ≤ t ^ 2 * T)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ D) (hD₁ : D ≤ 1 / 10) :
    score r t Q κ (1 / (r + c)) (1 / (1 + z)) D x ≤
      if x < T / 2 then phi z - (t / 256) * (x * (D - x) + T * x)
      else phi (c / r) - (t / 256) * (x * (D - x) + T * (D - x)) := by
  have hγ := mul_le_mul_of_nonneg_right hγ₁ ht.le
  have hγp : 0 ≤ γ := by linarith only [hγ₀]
  have hr₀ : 99 / 100 ≤ r := by linarith only [hr, hγ, ht₁]
  have hr₁ : r ≤ 1 := by linarith only [hr, mul_nonneg hγp ht.le]
  have hrp : 0 < r := by linarith only [hr₀]
  have htsq : t ^ 2 ≤ 1 / 100 := by
    have h := pow_le_pow_left₀ ht.le (show t ≤ 1 / 10 by linarith only [ht₁]) 2
    norm_num at h
    exact h
  have htT := mul_le_mul_of_nonneg_right htsq hT.le
  obtain ⟨hc₀, hc₁⟩ := abs_le.mp hcT
  obtain ⟨hz₀, hz₁⟩ := abs_le.mp hzT
  have hc_low : 7 / 8 * T ≤ c := by
    have hl : 99 / 100 * T ≤ c / r := by linarith only [hc₀, htT]
    have hm := mul_le_mul_of_nonneg_right hr₀ (show 0 ≤ 99 / 100 * T by positivity)
    have h := (le_div_iff₀ hrp).mp hl
    linarith only [hm, h, hT]
  have hc_high : c ≤ 1 / 10 := by
    have hu : c / r ≤ 101 / 100 * T := by linarith only [hc₁, htT]
    have hm := mul_le_mul_of_nonneg_right hr₁ (show 0 ≤ 101 / 100 * T by positivity)
    have h := (div_le_iff₀ hrp).mp hu
    linarith only [hm, h, hT₁]
  have hz_low : 7 / 8 * T ≤ z := by linarith only [hz₀, htT, hT]
  have hz_high : z ≤ 1 / 10 := by linarith only [hz₁, htT, hT₁]
  have hc : 0 ≤ c := by linarith only [hc_low, hT]
  have hz : 0 ≤ z := by linarith only [hz_low, hT]
  have hcr := div_nonneg hc hrp.le
  have hgap : |phi (c / r) - phi z| ≤ 4 * t ^ 2 * T ^ 2 := by
    apply abs_le.mpr
    constructor
    · have h := phi_diff_le (t := t) hcr hz hT (by linarith only [hz₁, htT, hT])
        (by linarith only [hc₀, hz₁])
      linarith only [h]
    · exact phi_diff_le (t := t) hz hcr hT (by linarith only [hc₁, htT, hT])
        (by linarith only [hc₁, hz₀])
  exact draft_rounding ht ht₁ hT hc_low hz_low hgap hx₀ hx₁
    (draft_mixture_le ht hQ₀ hQ₁ hκ hγp hγ₁ hr₀ hr₁ hr hc hc_high hz hz_high hx₀ hx₁ hD₁)

end SmallSignal

end Networks.LupinScalar
