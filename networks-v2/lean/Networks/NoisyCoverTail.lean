import Networks.NoisyCoverAccept
import Letters.PackingLLN

namespace Networks.NoisyCover

open Set MeasureTheory Filter
open scoped ENNReal Topology

theorem rejection_pow_le_exp {p : ℝ≥0∞} (hp : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * p.toReal)) := by
  have hfinite : (1 - p) ^ n ≠ ∞ := ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
    tsub_le_self)
  have hpReal : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  rw [← ENNReal.ofReal_toReal hfinite, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hp ENNReal.one_ne_top, ENNReal.toReal_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1 - p.toReal) ^ n ≤ (Real.exp (-p.toReal)) ^ n :=
      pow_le_pow_left₀ (sub_nonneg.mpr hpReal) (by linarith [Real.add_one_le_exp (-p.toReal)]) n
    _ = Real.exp (-(n : ℝ) * p.toReal) := by rw [← Real.exp_nat_mul, mul_neg, neg_mul]

/-- Separate local test-channel tail from finite-book failure before averaging over the
observation. Convexity of the failure probability is not needed. -/
theorem rejection_pow_le_tail_add_exp {g c : ℝ≥0∞} (hg : g ≤ 1) (hc : c ≤ 1) (n : ℕ) :
    (1 - c * g) ^ n ≤ 2 * (1 - g) +
      ENNReal.ofReal (Real.exp (-(n : ℝ) * c.toReal / 2)) := by
  have hcg : c * g ≤ 1 := by
    calc
      c * g ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  by_cases h : 1 / 2 ≤ g.toReal
  · refine (rejection_pow_le_exp hcg n).trans ((ENNReal.ofReal_le_ofReal ?_).trans (le_add_self))
    apply Real.exp_le_exp.mpr
    rw [ENNReal.toReal_mul]
    calc
      _ = -((n : ℝ) * c.toReal * g.toReal) := by ring
      _ ≤ -((n : ℝ) * c.toReal * (1 / 2)) := neg_le_neg (by gcongr)
      _ = _ := by ring
  · have hsmall : (1 : ℝ≥0∞) ≤ 2 * (1 - g) := by
      apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))).mp
      rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hg ENNReal.one_ne_top]
      norm_num at *
      linarith
    exact (pow_le_one₀ (zero_le) tsub_le_self).trans (hsmall.trans le_self_add)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a product of one-letter densities, the upper likelihood clipping tail vanishes at
every strictly larger per-letter log threshold. -/
theorem likelihood_tail_tendsto_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {score : Ω → ℝ} (hm : Measurable score) (hi : Integrable score μ)
    {rate : ℝ} (hr : (∫ x, score x ∂μ) < rate) :
    Tendsto (fun n : ℕ => (Measure.pi (fun _ : Fin n => μ))
      {x | ENNReal.ofReal (Real.exp ((n : ℝ) * rate)) <
        ENNReal.ofReal (Real.exp (∑ i, score (x i)))}) atTop (𝓝 0) := by
  apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
  have he (n : ℕ) : {x : Fin n → Ω | ENNReal.ofReal (Real.exp ((n : ℝ) * rate)) <
        ENNReal.ofReal (Real.exp (∑ i, score (x i)))} =
      {x | (n : ℝ) * rate < ∑ i, score (x i)} := by
    ext x
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).trans Real.exp_lt_exp
  simpa only [he, measureReal_def] using Letters.PackingLLN.upper hm hi hr

/-- Exponentially many proposal slots make the uniformly small all-rejected term vanish. -/
theorem missBound_tendsto_zero {r c : ℝ} (hcr : c < r) (k : ℕ → ℕ)
    (hk : ∀ n : ℕ, Real.exp ((n : ℝ) * r - Real.log 2) ≤ (k n : ℝ)) :
    Tendsto (fun n => ENNReal.ofReal (Real.exp (-(k n : ℝ) *
      ((ENNReal.ofReal (Real.exp ((n : ℝ) * c)))⁻¹).toReal / 2))) atTop (𝓝 0) := by
  have hlower : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (r-c)) / 4) atTop atTop :=
    (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (sub_pos.mpr hcr))).atTop_div_const (by norm_num)
  have hcomparison (n : ℕ) : Real.exp ((n : ℝ) * (r-c)) / 4 ≤
      (k n : ℝ) * (Real.exp ((n : ℝ) * c))⁻¹ / 2 := by
    calc
      _ = Real.exp ((n : ℝ) * r - Real.log 2) * (Real.exp ((n : ℝ) * c))⁻¹ / 2 := by
        rw [mul_sub, Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ _ := by gcongr; exact hk n
  have htop : Tendsto (fun n => (k n : ℝ) * (Real.exp ((n : ℝ) * c))⁻¹ / 2) atTop atTop :=
    tendsto_atTop_mono hcomparison hlower
  simpa only [Function.comp_def, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.ofReal_zero, neg_div, neg_mul] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop)

end Networks.NoisyCover
