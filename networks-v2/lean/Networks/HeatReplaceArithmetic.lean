import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Scalar estimates for the coupling and Hermite terms in weak-interference replacement. -/

namespace Networks.Heat

variable {ε t F j D m ξ B r : ℝ}

private theorem sq_eps_le_eps (he : 0 < ε) (he₁ : ε ≤ 1) : ε ^ 2 ≤ ε := by
  simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left he₁ he.le

private theorem t_le_eps_sq (he : 0 < ε) (he₁ : ε ≤ 1)
    (ht₄ : t ≤ ε ^ 4) : t ≤ ε ^ 2 := by
  have h := pow_le_pow_left₀ (sq_nonneg ε) (sq_eps_le_eps he he₁) 2
  exact ht₄.trans (by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact h)

private theorem a_le_one (he : 0 < ε) (he₁ : ε ≤ 1) (ht₄ : t ≤ ε ^ 4) :
    t / ε ≤ 1 :=
  (div_le_iff₀ he).mpr (by
    rw [one_mul]
    exact (t_le_eps_sq he he₁ ht₄).trans (sq_eps_le_eps he he₁))

private theorem sqrt_threshold_mul_sqrt (hF : 0 < F) (hj : 0 ≤ j) :
    Real.sqrt (j / F) * Real.sqrt F = Real.sqrt j := by
  rw [← Real.sqrt_mul (div_nonneg hj hF.le), div_mul_cancel₀ _ hF.ne']

/-- The product of the noise, displacement and Fisher square roots. -/
theorem heatReplace_mixed_sqrt (he : 0 ≤ ε) (ht : 0 ≤ t) (hF : 0 ≤ F) :
    (Real.sqrt t * Real.sqrt (ε * F)) * Real.sqrt j =
      Real.sqrt (ε * t * F * j) := by
  rw [← Real.sqrt_mul ht, ← Real.sqrt_mul (mul_nonneg ht (mul_nonneg he hF))]
  congr 1
  ring

/-- Aggregate the unweighted heat costs and the deficits after scaling by `t`. -/
theorem heatReplace_smoothed_tail_bound {base deficit c : ℝ} (ht : 0 ≤ t)
    (hbase : 0 ≤ base) (hdeficit : 0 ≤ deficit) (hB : base + t * deficit ≤ B)
    (htc : t ≤ c) (hξc : ξ ≤ c) :
    t * (base + ξ * deficit) ≤ c * B := by
  have h₁ := mul_le_mul_of_nonneg_right htc hbase
  have h₂ := mul_le_mul_of_nonneg_right hξc (mul_nonneg ht hdeficit)
  calc
    _ ≤ c * (base + t * deficit) := by nlinarith only [h₁, h₂]
    _ ≤ c * B := mul_le_mul_of_nonneg_left hB (ht.trans htc)

/-- Cost of the marginal Gaussian coupling before the dependence correction. -/
theorem heatReplace_distance_bound {base deficit : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1)
    (ht : 0 ≤ t) (ht₄ : t ≤ ε ^ 4) (hF : 0 ≤ F) (hD : D ≤ ε ^ 2 * F)
    (hξ : ξ ≤ ε ^ 2) (hbase : 0 ≤ base) (hdeficit : 0 ≤ deficit)
    (hB : base + t * deficit ≤ F) :
    t * (base + (ε + ξ) * deficit) + (t / ε) * D ≤ 3 * ε * F := by
  have hs := sq_eps_le_eps he he₁
  have htail := heatReplace_smoothed_tail_bound ht hbase hdeficit hB
    (c := 2 * ε) (ξ := ε + ξ)
    (by linarith only [t_le_eps_sq he he₁ ht₄, hs, he])
    (by linarith only [hξ, hs])
  have hdist : (t / ε) * D ≤ ε * F := calc
    _ ≤ (t / ε) * (ε ^ 2 * F) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ ε ^ 2 * F := mul_le_of_le_one_left (by positivity) (a_le_one he he₁ ht₄)
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hF
  linarith only [htail, hdist]

/-- In the replacement coupling, the two errors use the same distance bound. -/
theorem heatReplace_coupling_bound (he : 0 < ε) (he₁ : ε ≤ 1)
    (ht : 0 ≤ t) (ht₄ : t ≤ ε ^ 4) (hF : 0 < F) (hj : 0 ≤ j)
    (hD : D ≤ ε ^ 2 * F) :
    Real.sqrt ((t / ε) * D) *
        (Real.sqrt ((t / ε) * j) + (1 + Real.sqrt (j / F)) * Real.sqrt (ε * F)) ≤
      2 * (ε * F + Real.sqrt (ε * t * F * j)) := by
  have ha := div_nonneg ht he.le
  have hdist : Real.sqrt ((t / ε) * D) ≤ Real.sqrt t * Real.sqrt (ε * F) := by
    rw [← Real.sqrt_mul ht]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (t / ε) * (ε ^ 2 * F) := mul_le_mul_of_nonneg_left hD ha
      _ = _ := by field_simp [he.ne']
  have hfirst : Real.sqrt ((t / ε) * D) * Real.sqrt ((t / ε) * j) ≤
      Real.sqrt (ε * t * F * j) :=
    (mul_le_mul hdist (Real.sqrt_le_sqrt (mul_le_of_le_one_left hj
      (a_le_one he he₁ ht₄))) (Real.sqrt_nonneg _) (by positivity)).trans_eq
        (heatReplace_mixed_sqrt he.le ht hF.le)
  have hsqrt_t : Real.sqrt t ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by
      simpa using (t_le_eps_sq he he₁ ht₄).trans ((sq_eps_le_eps he he₁).trans he₁)⟩
  have hsqrt_ε : Real.sqrt ε ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using he₁⟩
  have hsecond :
      Real.sqrt ((t / ε) * D) * ((1 + Real.sqrt (j / F)) * Real.sqrt (ε * F)) ≤
        ε * F + Real.sqrt (ε * t * F * j) := by
    calc
      _ ≤ (Real.sqrt t * Real.sqrt (ε * F)) *
          ((1 + Real.sqrt (j / F)) * Real.sqrt (ε * F)) :=
        mul_le_mul_of_nonneg_right hdist (by positivity)
      _ = (Real.sqrt t * (ε * F)) +
          Real.sqrt ε * ((Real.sqrt t * Real.sqrt (ε * F)) * Real.sqrt j) := by
        rw [show
          (1 + Real.sqrt (j / F)) * Real.sqrt (ε * F) =
            Real.sqrt (ε * F) + Real.sqrt ε * Real.sqrt j by
          rw [add_mul, one_mul, Real.sqrt_mul he.le]
          rw [show Real.sqrt (j / F) * (Real.sqrt ε * Real.sqrt F) =
            Real.sqrt ε * (Real.sqrt (j / F) * Real.sqrt F) by ring,
            sqrt_threshold_mul_sqrt hF hj]]
        rw [show (Real.sqrt t * Real.sqrt (ε * F)) *
              (Real.sqrt (ε * F) + Real.sqrt ε * Real.sqrt j) =
            Real.sqrt t * (Real.sqrt (ε * F)) ^ 2 +
              Real.sqrt ε * ((Real.sqrt t * Real.sqrt (ε * F)) * Real.sqrt j) by ring,
          Real.sq_sqrt (mul_nonneg he.le hF.le)]
      _ ≤ _ := by
        rw [heatReplace_mixed_sqrt he.le ht hF.le]
        exact add_le_add (mul_le_of_le_one_left (by positivity) hsqrt_t)
          (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsqrt_ε)
  rw [mul_add]
  linarith only [hfirst, hsecond, mul_nonneg he.le hF.le]

/-- Variance at most `ε² F` pairs with variance at most `(t / ε) j`. -/
theorem heatReplace_high_centered_bound (he : 0 < ε) (hF : 0 ≤ F) :
    Real.sqrt (ε ^ 2 * F) * Real.sqrt ((t / ε) * j) =
      Real.sqrt (ε * t * F * j) := by
  rw [← Real.sqrt_mul (mul_nonneg (sq_nonneg ε) hF)]
  congr 1
  field_simp [he.ne']

/-- A factor `t / ε` in Hermite degrees at least two is at most `√t`. -/
theorem heatReplace_higher_hermite_bound (he : 0 < ε) (he₁ : ε ≤ 1)
    (ht : 0 ≤ t) (ht₄ : t ≤ ε ^ 4) :
    (t / ε) * Real.sqrt (ε * F * j) ≤ Real.sqrt (ε * t * F * j) := by
  have hsqrt : Real.sqrt t ≤ ε :=
    Real.sqrt_le_iff.mpr ⟨he.le, t_le_eps_sq he he₁ ht₄⟩
  have ha : t / ε ≤ Real.sqrt t := (div_le_iff₀ he).mpr (by
    simpa only [Real.mul_self_sqrt ht] using
      mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg t))
  calc
    _ ≤ Real.sqrt t * Real.sqrt (ε * F * j) :=
      mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul ht]
      congr 1
      ring

/-- The high spectral threshold limits the expected rank. -/
theorem heatReplace_high_rank_bound (hF : 0 < F) (hj : 0 ≤ j)
    (hr : (1 + Real.sqrt (j / F)) ^ 2 * r ≤ 2 * j) : r ≤ 2 * F := by
  have hthreshold : j ≤ (1 + Real.sqrt (j / F)) ^ 2 * F := by
    calc
      j = (Real.sqrt (j / F)) ^ 2 * F := by
        rw [Real.sq_sqrt (div_nonneg hj hF.le), div_mul_cancel₀ _ hF.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) 2) hF.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1 + Real.sqrt (j / F)) ^ 2)
  linarith only [hr, hthreshold]

/-- The projected energy bound at smoothing variance `ε²`. -/
theorem heatReplace_high_spatial_bound (he : 0 < ε) (he₁ : ε ≤ 1)
    (ht : 0 ≤ t) (ht₄ : t ≤ ε ^ 4) (hF : 0 ≤ F)
    (hD : D ≤ ε ^ 2 * F) (hξ : ξ ≤ ε ^ 2) (hB : 0 ≤ B)
    (hBF : B ≤ F) (hr : r ≤ 2 * F) :
    (t / ε + t / ε ^ 2) * r + (t + ε ^ 2 + ξ) * B + (t / ε ^ 2) * D ≤
      8 * ε ^ 2 * F := by
  have hv : 0 < ε ^ 2 := by positivity
  have ht₂ := t_le_eps_sq he he₁ ht₄
  have ha : t / ε ≤ ε ^ 2 := (div_le_iff₀ he).mpr (ht₄.trans (by
    calc
      _ = ε ^ 2 * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq_eps_le_eps he he₁) hv.le))
  have hav : t / ε ^ 2 ≤ ε ^ 2 := (div_le_iff₀ hv).mpr (ht₄.trans_eq (by ring))
  have hrank : (t / ε + t / ε ^ 2) * r ≤ 4 * ε ^ 2 * F := by
    calc
      _ ≤ (t / ε + t / ε ^ 2) * (2 * F) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ (ε ^ 2 + ε ^ 2) * (2 * F) :=
        mul_le_mul_of_nonneg_right (add_le_add ha hav) (by positivity)
      _ = _ := by ring
  have htail : (t + ε ^ 2 + ξ) * B ≤ 3 * ε ^ 2 * F := by
    calc
      _ ≤ (3 * ε ^ 2) * B := mul_le_mul_of_nonneg_right (by linarith only [ht₂, hξ]) hB
      _ ≤ _ := mul_le_mul_of_nonneg_left hBF (by positivity)
  have hdependence : (t / ε ^ 2) * D ≤ ε ^ 2 * F := by
    refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
    exact mul_le_of_le_one_left (by positivity) (hav.trans ((sq_eps_le_eps he he₁).trans he₁))
  linarith only [hrank, htail, hdependence]

/-- The number of conditional copies makes the within-class variance at most
`ε` times the original variance. If the squared conditional mean has the same
factor, the averaged variance is at most `2 * ε` times the original. -/
theorem heatReplace_resample_variance_bound {s variance : ℝ}
    (he : 0 < ε) (hm : 1 / ε ≤ m) (hs : s ≤ ε) (hV : 0 ≤ variance) :
    (1 / m + s) * variance ≤ (2 * ε) * variance := by
  have hm₀ := (div_pos zero_lt_one he).trans_le hm
  have hmε : 1 / m ≤ ε := (div_le_iff₀ hm₀).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp hm)
  exact mul_le_mul_of_nonneg_right (by linarith only [hmε, hs]) hV

/-- Independent Gaussian replacement and averaging of the low modes. -/
theorem heatReplace_low_variance_bound (he : 0 < ε) (ht : 0 ≤ t) (hF : 0 < F)
    (hj : 0 ≤ j) (hD : D ≤ ε ^ 2 * F) (hm : 0 ≤ m) (hm₂ : m ≤ 2 / ε) :
    (t / ε) * ε * j + (1 + Real.sqrt (j / F)) ^ 2 * (t / ε) * m * D ≤
      5 * t * (j + F) := by
  have hs := Real.sq_sqrt (div_nonneg hj hF.le)
  have hs' : Real.sqrt (j / F) ^ 2 * F = j := by
    rw [hs, div_mul_cancel₀ _ hF.ne']
  have hthreshold : (1 + Real.sqrt (j / F)) ^ 2 * F ≤ 2 * (F + j) := by
    have h := mul_nonneg (sq_nonneg (1 - Real.sqrt (j / F))) hF.le
    nlinarith only [h, hs']
  have hdependence : (t / ε) * m * D ≤ 2 * t * F := by
    calc
      _ ≤ (t / ε) * m * (ε ^ 2 * F) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = m * ((t / ε) * (ε ^ 2 * F)) := by ring
      _ ≤ (2 / ε) * ((t / ε) * (ε ^ 2 * F)) := mul_le_mul_of_nonneg_right hm₂ (by positivity)
      _ = _ := by field_simp [he.ne']
  have hlow :
      (1 + Real.sqrt (j / F)) ^ 2 * (t / ε) * m * D ≤ 4 * t * (F + j) := by
    calc
      _ = (1 + Real.sqrt (j / F)) ^ 2 * ((t / ε) * m * D) := by ring
      _ ≤ (1 + Real.sqrt (j / F)) ^ 2 * (2 * t * F) :=
        mul_le_mul_of_nonneg_left hdependence (sq_nonneg _)
      _ = (2 * t) * ((1 + Real.sqrt (j / F)) ^ 2 * F) := by ring
      _ ≤ (2 * t) * (2 * (F + j)) := mul_le_mul_of_nonneg_left hthreshold (by positivity)
      _ = _ := by ring
  rw [div_mul_cancel₀ _ he.ne']
  nlinarith only [hlow, mul_nonneg ht hF.le]

/-- The last Cauchy–Schwarz product after the low modes have been averaged. -/
theorem heatReplace_low_centered_bound (he : 0 < ε) (he₁ : ε ≤ 1)
    (ht : 0 ≤ t) (ht₄ : t ≤ ε ^ 4) (hF : 0 < F) (hj : 0 ≤ j)
    (hD : D ≤ ε ^ 2 * F) (hm : 0 ≤ m) (hm₂ : m ≤ 2 / ε) :
    Real.sqrt (ε * F) * Real.sqrt
        ((t / ε) * ε * j + (1 + Real.sqrt (j / F)) ^ 2 * (t / ε) * m * D) ≤
      3 * (ε * F + Real.sqrt (ε * t * F * j)) := by
  have hvariance := heatReplace_low_variance_bound he ht hF hj hD hm hm₂
  have htε := (t_le_eps_sq he he₁ ht₄).trans (sq_eps_le_eps he he₁)
  have hsum : Real.sqrt (ε * F * (t * (j + F))) ≤
      ε * F + Real.sqrt (ε * t * F * j) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have hFpart := mul_le_mul_of_nonneg_right htε (by positivity : 0 ≤ ε * F * F)
    have hcross := mul_nonneg (mul_nonneg he.le hF.le) (Real.sqrt_nonneg (ε * t * F * j))
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ ε * t * F * j)
    nlinarith only [hFpart, hcross, hsq]
  calc
    _ ≤ Real.sqrt (ε * F) * Real.sqrt (9 * (t * (j + F))) := by
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _)
      nlinarith only [hvariance, mul_nonneg ht (add_nonneg hj hF.le)]
    _ = 3 * Real.sqrt (ε * F * (t * (j + F))) := by
      have h9 : Real.sqrt (9 : ℝ) = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), h9]
      rw [Real.sqrt_mul (mul_nonneg he.le hF.le)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)

end Networks.Heat
