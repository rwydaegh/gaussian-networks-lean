import Networks.RangePrice

/-! Local nominal errors imply the two uniform core asymptotics. -/

noncomputable section

namespace Networks.Range

open Filter Set
open scoped Topology

/-- At fixed h and j, every vertex outside the final L copies
contributes to the constant term. P and Q are the fixed powers b² and r b'². -/
structure Vertical where
  constant : ℝ
  P : ℝ
  Q : ℝ
  w : ℝ

namespace Vertical

def rank (v : Vertical) (L h : ℕ) (z : ℝ) : ℝ :=
  v.w + (gridMu h)^5 / (3 * L) * z

def rate (v : Vertical) (L h : ℕ) (z : ℝ) : ℝ :=
  v.constant + L * fixedRate v.P v.Q (v.rank L h z)

/-- The price and rate tests only use the base of the selected segment. -/
structure Nominal (v : Vertical) (L h : ℕ) (a B C₀ : ℝ) : Prop where
  positiveP : 0 < v.P
  positiveQ : 0 < v.Q
  rank_lo : a ≤ v.w
  rank_hi : v.rank L h 1 ≤ 1 - a
  price : |fixedPrice v.P v.Q v.w - gridMu h| ≤ (gridMu h)^8
  value : |v.rate L h 0 - C₀| ≤ B * (gridMu h)^8

variable {v : Vertical} {L h : ℕ} {a B C₀ z : ℝ}

theorem rank_change (hL : 0 < L) (hz : z ∈ Icc (0 : ℝ) 1) :
    v.w ≤ v.rank L h z ∧ v.rank L h z ≤ v.rank L h 1 ∧
      v.rank L h z - v.w ≤ (gridMu h)^5 := by
  have hp := gridMu_pos h
  have hs : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hm := mul_le_mul_of_nonneg_left hz.2
    (by positivity : 0 ≤ (gridMu h)^5 / (3 * L))
  unfold rank
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hz.1),
    add_le_add_right hm _,?_⟩
  rw [add_sub_cancel_left]
  exact hm.trans (by rw [mul_one]; exact div_le_self (by positivity) (by linarith))

theorem price_near (hL : 0 < L) (ha : 0 < a) (hv : v.Nominal L h a B C₀)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    |fixedPrice v.P v.Q (v.rank L h z) - gridMu h| ≤
      (2 / a) * (gridMu h)^5 + (gridMu h)^8 := by
  obtain ⟨hl,hu,hd⟩ := rank_change (v := v) (h := h) hL hz
  have he := fixedPrice_lipschitz hv.positiveP hv.positiveQ ha hv.rank_lo hl
    (hu.trans hv.rank_hi)
  exact (abs_sub_le _ (fixedPrice v.P v.Q v.w) _).trans
    (add_le_add (he.trans (mul_le_mul_of_nonneg_left hd (by positivity))) hv.price)

theorem rate_deriv (hL : 0 < L) (ha : 0 < a) (hv : v.Nominal L h a B C₀)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (v.rate L h)
      ((gridMu h)^5 / 6 * fixedPrice v.P v.Q (v.rank L h z)) z := by
  obtain ⟨hl,hu,_⟩ := rank_change (v := v) (h := h) hL hz
  have hd := fixedRate_deriv hv.positiveP hv.positiveQ (ha.trans_le (hv.rank_lo.trans hl))
    (hu.trans_lt (hv.rank_hi.trans_lt (by linarith)))
  have hr : HasDerivAt (v.rank L h) ((gridMu h)^5 / (3 * L)) z := by
    have hcalc := (((hasDerivAt_id' z).const_mul
      ((gridMu h)^5 / (3 * L))).const_add v.w)
    rw [mul_one] at hcalc
    exact hcalc
  convert (((hd.comp z hr).const_mul (L : ℝ)).const_add v.constant) using 1
  · rfl
  · have hl' : (L : ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem gridMu_pow (h n : ℕ) : (gridMu h)^n = (1/2 : ℝ)^(n*h) := by
  rw [Nat.mul_comm n h,pow_mul]
  simp only [gridMu,div_pow,one_pow]

theorem gridMu_zero : Tendsto gridMu atTop (𝓝 0) := by
  unfold gridMu
  simpa only [div_pow,one_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))

/-- The factor 1/6 is independent of the number of copies. -/
def coreCurve (L : ℕ) (hL : 0 < L) (a B C₀ : ℝ) (ha : 0 < a)
    (V : ℕ → ℕ → Vertical)
    (hv : ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) → (V h j).Nominal L h a B C₀) :
    CoreCurve C₀ where
  C h j := (V h j).rate L h
  base := by
    intro ε hε
    have ht : Tendsto (fun h => B * (gridMu h)^2) atTop (𝓝 0) := by
      simpa using (gridMu_zero.pow 2).const_mul B
    filter_upwards [hv,ht.eventually (gt_mem_nhds hε)] with h hn hs
    intro j hj
    rw [← gridMu_pow]
    refine (hn j hj).value.trans ?_
    calc
      _ = B * (gridMu h)^2 * (gridMu h)^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs.le (by positivity)
  slope := by
    intro ε hε
    have ht : Tendsto (fun h => 2 / a * (gridMu h)^4 + (gridMu h)^7) atTop (𝓝 0) := by
      simpa using ((gridMu_zero.pow 4).const_mul (2/a)).add (gridMu_zero.pow 7)
    filter_upwards [hv,ht.eventually (gt_mem_nhds hε)] with h hn hs
    intro j hj z hz
    have hd := rate_deriv hL ha (hn j hj) hz
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv, ← gridMu_pow]
    have hpos := gridMu_pos h
    let s := fixedPrice (V h j).P (V h j).Q ((V h j).rank L h z)
    change |(gridMu h)^5 / 6 * s - (gridMu h)^6 / 6| ≤ _
    rw [show (gridMu h)^5 / 6 * s - (gridMu h)^6 / 6 =
          (gridMu h)^5 / 6 * (s - gridMu h) by ring,
        abs_mul,abs_of_pos (by positivity : 0 < (gridMu h)^5 / 6)]
    refine (mul_le_mul_of_nonneg_left (price_near hL ha (hn j hj) hz)
      (by positivity : 0 ≤ (gridMu h)^5 / 6)).trans ?_
    calc
      _ = ((2/a * (gridMu h)^4 + (gridMu h)^7) / 6) * (gridMu h)^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Vertical
end Networks.Range

