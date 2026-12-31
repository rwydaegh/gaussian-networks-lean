import Networks.Slope

/-! Simultaneous calibration of the nominal rate and the rank price. -/

noncomputable section

namespace Networks.Range

open Set Filter
open scoped Topology

/-- The contribution of a single vertex at rank fraction `w`, in nats. -/
def nominalRate (w u v : ℝ) : ℝ :=
  (w * Real.log (1 + u) + (1 - w) * Real.log (1 + v)) / 2

/-- The coefficient of the rank fraction in the doubled bound. -/
def nominalPrice (u v : ℝ) : ℝ :=
  Networks.phi u - Networks.phi v

set_option maxHeartbeats 600000 in
/-- A common interval of nonnegative prices is attained at exactly the nominal rate,
uniformly for rank fractions bounded away from zero and one. -/
theorem nominal_exists_exact {a T ρ : ℝ} (ha : 0 < a) (hT : 0 < T) (hρ : 0 < ρ) :
    ∃ η > 0, ∀ {w s : ℝ}, a ≤ w → w ≤ 1 - a → 0 ≤ s → s ≤ η →
      ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ |u - T| < ρ ∧ |v - T| < ρ ∧
        nominalRate w u v = Real.log (1 + T) / 2 ∧ nominalPrice u v = s := by
  let d := min (T / 2) (ρ / 2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdT : d < T := (min_le_left _ _).trans_lt (by linarith)
  have hdρ : d < ρ := (min_le_right _ _).trans_lt (by linarith)
  let H := Real.log (1 + T)
  let lo := Real.log (1 + (T - d))
  let hi := Real.log (1 + (T + d))
  have hlo : lo < H := Real.log_lt_log (by linarith) (by linarith)
  have hhi : H < hi := Real.log_lt_log (by positivity) (by linarith)
  have hH_exp : Real.exp H = 1 + T := Real.exp_log (by positivity)
  have hlo_exp : Real.exp lo = 1 + (T - d) := Real.exp_log (by linarith)
  have hhi_exp : Real.exp hi = 1 + (T + d) := Real.exp_log (by linarith)
  let e := min (H - lo) (hi - H)
  have he : 0 < e := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  have helo : lo ≤ H - e := by
    have := min_le_left (H - lo) (hi - H)
    dsimp [e]
    linarith
  have hehi : H + e ≤ hi := by
    have := min_le_right (H - lo) (hi - H)
    dsimp [e]
    linarith
  let umin := Real.exp (H + a * e) - 1
  have hTumin : T < umin := by
    have h := Real.exp_lt_exp.mpr (lt_add_of_pos_right H (mul_pos ha he))
    rw [hH_exp] at h
    dsimp [umin]
    linarith
  let η := nominalPrice umin T
  have hη : 0 < η :=
    sub_pos.mpr (Networks.phi_strictMonoOn hT (hT.trans hTumin) hTumin)
  refine ⟨η, hη, ?_⟩
  intro w s hwlo hwhi hs hsη
  have hw : 0 < w := ha.trans_le hwlo
  have hw1 : w < 1 := hwhi.trans_lt (by linarith)
  let u (x : ℝ) := Real.exp (H + (1 - w) * x) - 1
  let v (x : ℝ) := Real.exp (H - w * x) - 1
  have hu0 : u 0 = T := by simp [u, hH_exp]
  have hv0 : v 0 = T := by simp [v, hH_exp]
  have hu_bounds (x : ℝ) (hx : x ∈ Icc 0 e) : T ≤ u x ∧ u x ≤ T + d := by
    have hnonneg : 0 ≤ (1 - w) * x := mul_nonneg (by linarith) hx.1
    have hle : (1 - w) * x ≤ e := calc
      (1 - w) * x ≤ 1 * x := mul_le_mul_of_nonneg_right (by linarith) hx.1
      _ ≤ e := by simpa using hx.2
    have h₁ := Real.exp_le_exp.mpr (show H ≤ H + (1 - w) * x by linarith)
    have h₂ := Real.exp_le_exp.mpr (show H + (1 - w) * x ≤ hi by linarith)
    rw [hH_exp] at h₁
    rw [hhi_exp] at h₂
    dsimp [u]
    constructor <;> linarith
  have hv_bounds (x : ℝ) (hx : x ∈ Icc 0 e) : T - d ≤ v x ∧ v x ≤ T := by
    have hnonneg : 0 ≤ w * x := mul_nonneg hw.le hx.1
    have hle : w * x ≤ e := calc
      w * x ≤ 1 * x := mul_le_mul_of_nonneg_right hw1.le hx.1
      _ ≤ e := by simpa using hx.2
    have h₁ := Real.exp_le_exp.mpr (helo.trans (sub_le_sub_left hle H))
    have h₂ := Real.exp_le_exp.mpr (show H - w * x ≤ H by linarith)
    rw [hlo_exp] at h₁
    rw [hH_exp] at h₂
    dsimp [v]
    constructor <;> linarith
  have hu_pos (x : ℝ) (hx : x ∈ Icc 0 e) : 0 < u x :=
    hT.trans_le (hu_bounds x hx).1
  have hv_pos (x : ℝ) (hx : x ∈ Icc 0 e) : 0 < v x :=
    (sub_pos.mpr hdT).trans_le (hv_bounds x hx).1
  have hprice0 : nominalPrice (u 0) (v 0) = 0 := by
    simp [nominalPrice, hu0, hv0]
  have hpriceE : η ≤ nominalPrice (u e) (v e) := by
    have he_mem : e ∈ Icc 0 e := ⟨he.le, le_rfl⟩
    have huemin : umin ≤ u e := by
      have h := mul_le_mul_of_nonneg_right (show a ≤ 1 - w by linarith) he.le
      exact sub_le_sub_right (Real.exp_le_exp.mpr (show H + a * e ≤ H + (1 - w) * e by
        linarith)) 1
    have hleft := Networks.phi_strictMonoOn.monotoneOn
      (show umin ∈ Ioi 0 from hT.trans hTumin) (show u e ∈ Ioi 0 from hu_pos e he_mem) huemin
    have hright := Networks.phi_strictMonoOn.monotoneOn
      (show v e ∈ Ioi 0 from hv_pos e he_mem) (show T ∈ Ioi 0 from hT) (hv_bounds e he_mem).2
    exact sub_le_sub hleft hright
  have hu_cont : Continuous u := by unfold u; fun_prop
  have hv_cont : Continuous v := by unfold v; fun_prop
  have hcont : ContinuousOn (fun x => nominalPrice (u x) (v x)) (Icc 0 e) := by
    intro x hx
    have huφ := (Networks.phi_hasDerivAt (by linarith [hu_pos x hx] :
      0 < 1 + u x)).continuousAt.comp hu_cont.continuousAt
    have hvφ := (Networks.phi_hasDerivAt (by linarith [hv_pos x hx] :
      0 < 1 + v x)).continuousAt.comp hv_cont.continuousAt
    exact (huφ.sub hvφ).continuousWithinAt
  have hs_mem : s ∈ Icc (nominalPrice (u 0) (v 0)) (nominalPrice (u e) (v e)) :=
    ⟨by simpa only [hprice0] using hs, hsη.trans hpriceE⟩
  obtain ⟨x, hx, hxs⟩ := intermediate_value_Icc he.le hcont hs_mem
  refine ⟨u x, v x, hu_pos x hx, hv_pos x hx, ?_, ?_, ?_, hxs⟩
  · have := hu_bounds x hx
    exact abs_lt.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := hv_bounds x hx
    exact abs_lt.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  · have hu_log : Real.log (1 + u x) = H + (1 - w) * x := by
      unfold u
      rw [show 1 + (Real.exp (H + (1 - w) * x) - 1) = Real.exp (H + (1 - w) * x) by ring,
        Real.log_exp]
    have hv_log : Real.log (1 + v x) = H - w * x := by
      unfold v
      rw [show 1 + (Real.exp (H - w * x) - 1) = Real.exp (H - w * x) by ring,
        Real.log_exp]
    change nominalRate w (u x) (v x) = H / 2
    rw [nominalRate, hu_log, hv_log]
    ring

/-- Every nonempty open interval above zero contains a positive dyadic. -/
theorem exists_dyadic_between {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ m n : ℕ, x < (m : ℝ) / 2 ^ n ∧ (m : ℝ) / 2 ^ n < y := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (y - x)) (by norm_num : (1 : ℝ) < 2)
  have hn_pos : 0 < (2 : ℝ) ^ n := by positivity
  have hn_mesh := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hn
  refine ⟨⌊x * (2 : ℝ) ^ n⌋₊ + 1, n, ?_, ?_⟩
  · apply (lt_div_iff₀ hn_pos).mpr
    push_cast
    exact Nat.lt_floor_add_one _
  · apply (div_lt_iff₀ hn_pos).mpr
    push_cast
    have := Nat.floor_le (mul_nonneg hx hn_pos.le)
    linarith only [this, hn_mesh]

set_option maxHeartbeats 1500000 in
/-- At every small prescribed price, positive dyadic gains approximate both the
nominal rate and that price to arbitrary precision. The allowable price interval
is independent of the rank fraction and of the other positive gain parameter `r`. -/
theorem nominal_exists_dyadic {a T ρ : ℝ} (ha : 0 < a) (hT : 0 < T) (hρ : 0 < ρ) :
    ∃ η > 0, ∀ {w r s ε : ℝ}, a ≤ w → w ≤ 1 - a → 0 < r →
      0 ≤ s → s ≤ η → 0 < ε →
      ∃ (m n k l : ℕ),
        let b : ℝ := (m : ℝ) / 2 ^ n
        let c : ℝ := (k : ℝ) / 2 ^ l
        let u := b ^ 2 / w
        let v := r * c ^ 2 / (1 - w)
        0 < b ∧ 0 < c ∧ |u - T| < ρ ∧ |v - T| < ρ ∧
          |nominalRate w u v - Real.log (1 + T) / 2| < ε ∧
          |nominalPrice u v - s| < ε := by
  obtain ⟨η, hη, hExact⟩ := nominal_exists_exact ha hT hρ
  refine ⟨η, hη, ?_⟩
  intro w r s ε hwlo hwhi hr hs hsη hε
  obtain ⟨u, v, hu, hv, huclose, hvclose, hrate, hprice⟩ := hExact hwlo hwhi hs hsη
  have hw : 0 < w := ha.trans_le hwlo
  have hw1 : 0 < 1 - w := by linarith
  let b := Real.sqrt (u * w)
  let c := Real.sqrt (v * (1 - w) / r)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  let U (z : ℝ × ℝ) := z.1 ^ 2 / w
  let V (z : ℝ × ℝ) := r * z.2 ^ 2 / (1 - w)
  have hU : U (b, c) = u := by
    change (Real.sqrt (u * w)) ^ 2 / w = u
    rw [Real.sq_sqrt (by positivity)]
    exact mul_div_cancel_right₀ _ hw.ne'
  have hV : V (b, c) = v := by
    change r * (Real.sqrt (v * (1 - w) / r)) ^ 2 / (1 - w) = v
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hr.ne', hw1.ne']
  have hU_cont : ContinuousAt U (b, c) := by
    unfold U
    fun_prop (disch := exact hw.ne')
  have hV_cont : ContinuousAt V (b, c) := by
    unfold V
    fun_prop (disch := exact hw1.ne')
  have hposU : 0 < 1 + U (b, c) := by rw [hU]; positivity
  have hposV : 0 < 1 + V (b, c) := by rw [hV]; positivity
  have hlogU : ContinuousAt (fun z => Real.log (1 + U z)) (b, c) := by
    have hg : ContinuousAt (fun z => 1 + U z) (b, c) := continuousAt_const.add hU_cont
    exact hg.log hposU.ne'
  have hlogV : ContinuousAt (fun z => Real.log (1 + V z)) (b, c) := by
    have hg : ContinuousAt (fun z => 1 + V z) (b, c) := continuousAt_const.add hV_cont
    exact hg.log hposV.ne'
  have hrate_cont : ContinuousAt (fun z => nominalRate w (U z) (V z)) (b, c) :=
    ((continuousAt_const.mul hlogU).add (continuousAt_const.mul hlogV)).div_const 2
  have hprice_cont : ContinuousAt (fun z => nominalPrice (U z) (V z)) (b, c) :=
    ((Networks.phi_hasDerivAt hposU).continuousAt.comp hU_cont).sub
      ((Networks.phi_hasDerivAt hposV).continuousAt.comp hV_cont)
  have heu : ∀ᶠ z in 𝓝 (b, c), |U z - T| < ρ :=
    (hU_cont.sub continuousAt_const).abs.eventually_lt continuousAt_const
      (by simpa only [Pi.sub_apply, hU] using huclose)
  have hev : ∀ᶠ z in 𝓝 (b, c), |V z - T| < ρ :=
    (hV_cont.sub continuousAt_const).abs.eventually_lt continuousAt_const
      (by simpa only [Pi.sub_apply, hV] using hvclose)
  have hef : ∀ᶠ z in 𝓝 (b, c), |nominalRate w (U z) (V z) - Real.log (1 + T) / 2| < ε :=
    (hrate_cont.sub continuousAt_const).abs.eventually_lt continuousAt_const
      (by simpa only [Pi.sub_apply, hU, hV, hrate, sub_self, abs_zero] using hε)
  have hes : ∀ᶠ z in 𝓝 (b, c), |nominalPrice (U z) (V z) - s| < ε :=
    (hprice_cont.sub continuousAt_const).abs.eventually_lt continuousAt_const
      (by simpa only [Pi.sub_apply, hU, hV, hprice, sub_self, abs_zero] using hε)
  have hgood : ∀ᶠ z in 𝓝 (b, c), |U z - T| < ρ ∧ |V z - T| < ρ ∧
      |nominalRate w (U z) (V z) - Real.log (1 + T) / 2| < ε ∧
      |nominalPrice (U z) (V z) - s| < ε :=
    heu.and (hev.and (hef.and hes))
  obtain ⟨δ, hδ, hδ_good⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨m, n, hb_lo, hb_hi⟩ := exists_dyadic_between hb.le (lt_add_of_pos_right b hδ)
  obtain ⟨k, l, hc_lo, hc_hi⟩ := exists_dyadic_between hc.le (lt_add_of_pos_right c hδ)
  have hdist : dist ((m : ℝ) / 2 ^ n, (k : ℝ) / 2 ^ l) (b, c) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    change dist ((m : ℝ) / 2 ^ n) b < δ ∧ dist ((k : ℝ) / 2 ^ l) c < δ
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hb_lo), abs_of_pos (sub_pos.mpr hc_lo)]
    exact ⟨by linarith only [hb_hi], by linarith only [hc_hi]⟩
  exact ⟨m, n, k, l, hb.trans hb_lo, hc.trans hc_lo, hδ_good hdist⟩

end Networks.Range
