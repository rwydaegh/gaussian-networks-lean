import Networks.ExactBase

noncomputable section

namespace Networks.Exact

/-- The response is positive and bounded by six times the square of the
number of users times the link scale. -/
theorem response_size {k : ℕ} {a d l u T C₀ p : ℝ}
    (hk : 0 < k) (hT : 0 < T) (ha : T < a ∧ a < 2 * T) (hd : T < d ∧ d < 2 * T)
    (hl : 0 < l) (hu : 0 < u) (hC₀ : 0 ≤ C₀)
    (hl2 : l ^ 2 < 11 / 10 * ((k : ℝ) * d - C₀))
    (hu2 : u / l < 1 / 10) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < (k : ℝ) * k * (a + d) + f l u p ∧
      (k : ℝ) * k * (a + d) + f l u p < 6 * (k : ℝ) ^ 2 * T := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkone : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have ha₀ : 0 < a := hT.trans ha.1
  have hd₀ : 0 < d := hT.trans hd.1
  have harg : 1 ≤ 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p) := by
    linarith only [sq_nonneg l, sq_nonneg u, (show 0 ≤ 2 * l * u * Real.sqrt (1 - p) by
      positivity)]
  have hf₀ : 0 ≤ f l u p := by
    unfold f
    exact div_nonneg (Real.log_nonneg harg) (by norm_num)
  have hsqrt : Real.sqrt (1 - p) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - p ≤ 1 by linarith only [hp.1])
  have hf : f l u p ≤ (l + u) ^ 2 / 2 := by
    unfold f
    have hlog := Real.log_le_sub_one_of_pos (show
        0 < 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p) by positivity)
    have hcross := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2 * l * u by positivity)
    nlinarith only [hlog, hcross]
  have hsum : l + u ≤ 11 / 10 * l := by
    linarith only [(div_lt_iff₀ hl).mp hu2]
  have hsq : (l + u) ^ 2 ≤ (11 / 10 * l) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  have hkd := mul_lt_mul_of_pos_left hd.2 hkpos
  have hfT : f l u p < 2 * (k : ℝ) * T := by
    nlinarith only [hf, hsq, hl2, hkd, hC₀, (show 0 < (k : ℝ) * T by positivity)]
  have hS : (k : ℝ) * k * (a + d) < 4 * (k : ℝ) ^ 2 * T := by
    have h := mul_lt_mul_of_pos_left (show a + d < 4 * T by linarith only [ha.2, hd.2])
      (show 0 < (k : ℝ) * k by positivity)
    nlinarith only [h]
  have hkT : (k : ℝ) * T ≤ (k : ℝ) ^ 2 * T := by
    have h := mul_le_mul_of_nonneg_right hkone (show 0 ≤ (k : ℝ) * T by positivity)
    nlinarith only [h]
  exact ⟨add_pos_of_pos_of_nonneg (by positivity) hf₀, by linarith only [hfT, hS, hkT]⟩

end Networks.Exact
