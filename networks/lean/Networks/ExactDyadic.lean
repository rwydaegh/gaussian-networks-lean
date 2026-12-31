import Networks.ExactBase

/-! Dyadic gains for the exact relay construction. -/

namespace Networks.Exact

/-- Every open interval with nonnegative lower endpoint contains a positive dyadic. -/
theorem exists_posDyadic_between {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ q : ℚ, PosDyadic q ∧ x < (q : ℝ) ∧ (q : ℝ) < y := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hxy)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hscale : 0 < (2 : ℝ) ^ n := by positivity
  let a := ⌊x * (2 : ℝ) ^ n⌋₊ + 1
  let q : ℚ := (a : ℚ) / 2 ^ n
  have hq : (q : ℝ) = (a : ℝ) / 2 ^ n := by simp [q]
  refine ⟨q, ⟨by dsimp [q, a]; positivity, a, n, rfl⟩, ?_, ?_⟩
  · rw [hq, lt_div_iff₀ hscale]
    simpa [a] using Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)
  · have hstep : (1 / (2 : ℝ) ^ n) < y - x := by
      simpa only [div_pow, one_pow] using hn
    have hfloor := Nat.floor_le (mul_nonneg hx hscale.le)
    have ha : (a : ℝ) ≤ x * (2 : ℝ) ^ n + 1 := by
      simpa [a] using add_le_add_right hfloor 1
    have hscaled := (div_lt_iff₀ hscale).mp hstep
    rw [hq, div_lt_iff₀ hscale]
    exact ha.trans_lt (by linarith [hscaled, sub_mul y x ((2 : ℝ) ^ n)])

private theorem D_lt_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : D x < D y := by
  have hs := (sq_lt_sq₀ hx (hx.trans hxy.le)).mpr hxy
  unfold D
  exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by linarith))
    (by norm_num)

private theorem D_sqrt_exp {x : ℝ} (hx : 0 ≤ x) :
    D (Real.sqrt (Real.exp (2 * x) - 1)) = x := by
  have hexp : 0 ≤ Real.exp (2 * x) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  unfold D
  rw [Real.sq_sqrt hexp, show 1 + (Real.exp (2 * x) - 1) = Real.exp (2 * x) by ring,
    Real.log_exp]
  ring

/-- The Gaussian link rates of positive dyadic gains meet every open positive rate interval. -/
theorem exists_posDyadic_D_between {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ q : ℚ, PosDyadic q ∧ x < D q ∧ D q < y := by
  let a := Real.sqrt (Real.exp (2 * x) - 1)
  let b := Real.sqrt (Real.exp (2 * y) - 1)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hexp : 0 ≤ Real.exp (2 * x) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hab : a < b := Real.sqrt_lt_sqrt hexp
    (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) 1)
  obtain ⟨q, hq, haq, hqb⟩ := exists_posDyadic_between ha hab
  refine ⟨q, hq, ?_, ?_⟩
  · rw [← D_sqrt_exp hx]
    exact D_lt_of_nonneg ha haq
  · rw [← D_sqrt_exp (hx.trans hxy.le)]
    exact D_lt_of_nonneg (ha.trans haq.le) hqb

private theorem j_half_lt_f_half {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u) :
    j l (1/2) < f l u (1/2) := by
  unfold j f
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.log_lt_log (by positivity)
  have ht : 0 ≤ 2 * l * u * Real.sqrt (1 - 1/2) := by positivity
  have hl₂ : 0 < l ^ 2 := by positivity
  nlinarith [sq_nonneg u]

/-- All five gains can be chosen positive dyadic using the channel size,
target rates and correlation bound. The common-link rate has the required
slack at the central power split. -/
theorem exists_exact_dyadic_gains {k : ℕ} {T C₀ K : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hTsmall : T < 1 / (40 * (k : ℝ)))
    (hC₀ : 0 ≤ C₀) (hC₀upper : C₀ ≤ 3 * (k : ℝ) * T / 4) (hK : 0 ≤ K) :
    ∃ e d l u b : ℚ, PosDyadic e ∧ PosDyadic d ∧ PosDyadic l ∧ PosDyadic u ∧
      PosDyadic b ∧ (T < D e ∧ D e < 2 * T) ∧ (T < D d ∧ D d < 2 * T) ∧
      let G₀ := (k : ℝ) * D d - C₀
      let α := (k : ℝ) / ((k : ℝ) + 5 + 3 * K)
      0 < G₀ ∧ G₀ < 1/20 ∧ G₀ < (l : ℝ)^2 ∧ (l : ℝ)^2 < 11 * G₀ / 10 ∧
        (u : ℝ) / (l : ℝ) < min (1/10) (α/2) ∧
        |D b - G₀ - f l u (1/2) + j l (1/2)| < G₀ / 100 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨e, he, helo, hehi⟩ := exists_posDyadic_D_between hT.le (show T < 2 * T by linarith)
  obtain ⟨d, hd, hdlo, hdhi⟩ := exists_posDyadic_D_between hT.le (show T < 2 * T by linarith)
  let G₀ := (k : ℝ) * D d - C₀
  let α := (k : ℝ) / ((k : ℝ) + 5 + 3 * K)
  have hG₀ : 0 < G₀ := by
    dsimp [G₀]
    linarith [mul_lt_mul_of_pos_left hdlo hk', mul_pos hk' hT]
  have hG₀small : G₀ < 1/20 := by
    have hscaled := (lt_div_iff₀ (show 0 < 40 * (k : ℝ) by positivity)).mp hTsmall
    calc
      G₀ ≤ (k : ℝ) * D d := sub_le_self _ hC₀
      _ < (k : ℝ) * (2 * T) := mul_lt_mul_of_pos_left hdhi hk'
      _ < 1/20 := by nlinarith only [hscaled]
  have hα : 0 < α := by
    dsimp [α]
    exact div_pos hk' (by positivity)
  have hupper : G₀ < 11 * G₀ / 10 := by linarith
  obtain ⟨l, hl, hllo, hlhi⟩ := exists_posDyadic_between (Real.sqrt_nonneg G₀)
    (Real.sqrt_lt_sqrt hG₀.le hupper)
  have hl' : 0 < (l : ℝ) := (Real.sqrt_nonneg G₀).trans_lt hllo
  have hlsqlo : G₀ < (l : ℝ)^2 := by
    simpa only [Real.sq_sqrt hG₀.le] using
      (sq_lt_sq₀ (Real.sqrt_nonneg G₀) hl'.le).mpr hllo
  have hlsqhi : (l : ℝ)^2 < 11 * G₀ / 10 := by
    simpa only [Real.sq_sqrt (hG₀.le.trans hupper.le)] using
      (sq_lt_sq₀ hl'.le (Real.sqrt_nonneg (11 * G₀ / 10))).mpr hlhi
  let β := min (1/10 : ℝ) (α/2)
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  obtain ⟨u, hu, hu', hub⟩ := exists_posDyadic_between (le_refl (0 : ℝ)) (mul_pos hβ hl')
  have huβ : (u : ℝ) / (l : ℝ) < β := (div_lt_iff₀ hl').mpr hub
  let w := G₀ + f l u (1/2) - j l (1/2)
  have hw : 0 ≤ w - G₀ / 100 := by
    dsimp [w]
    linarith [j_half_lt_f_half hl' hu'.le]
  have hww : w - G₀ / 100 < w + G₀ / 100 := by linarith
  obtain ⟨b, hb, hblo, hbhi⟩ := exists_posDyadic_D_between hw hww
  refine ⟨e, d, l, u, b, he, hd, hl, hu, hb, ⟨helo, hehi⟩, ⟨hdlo, hdhi⟩,
    hG₀, hG₀small, hlsqlo, hlsqhi, huβ, ?_⟩
  exact abs_lt.mpr ⟨by dsimp [w] at hblo; linarith, by dsimp [w] at hbhi; linarith⟩

end Networks.Exact
