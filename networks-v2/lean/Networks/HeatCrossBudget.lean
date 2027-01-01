import Mathlib.Analysis.Real.Sqrt

/-! The scalar budget for the three Gaussian cross terms. -/

noncomputable section

namespace Networks.Heat

/-- Each bilinear estimate uses the same prediction and complementary energy
budgets. Multiplying the two square roots gives the linear error budget. -/
theorem three_cross_budget
    {b d f g σ ε P H a : ℝ} (z v : Fin 3 → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbf : b ≤ f) (hg : 0 < g) (hσ : 0 < σ)
    (hε : σ = ε * Real.sqrt g) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (ha : a ≤ f / g) (hv : ∀ j, v j ≤ H ^ 2 * (f / g))
    (hz : ∀ j, |z j| ≤ P * (σ * Real.sqrt b + Real.sqrt d) *
      (4 * Real.sqrt a + Real.sqrt (v j))) :
    |z 0| + |z 1| + |z 2| ≤ 6 * P * (4 + H) * ε * (f + d / σ ^ 2) := by
  let fStar := f + d / σ ^ 2
  have hf : 0 ≤ f := hb.trans hbf
  have hfs : f ≤ fStar := le_add_of_nonneg_right (div_nonneg hd (sq_nonneg _))
  have hs : 0 ≤ fStar := hf.trans hfs
  have hds : d ≤ σ ^ 2 * fStar := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have hds := (div_le_iff₀ hσ2).1
      (show d / σ ^ 2 ≤ fStar from le_add_of_nonneg_left hf)
    simpa only [mul_comm] using hds
  have hdroot : Real.sqrt d ≤ σ * Real.sqrt fStar := by
    calc
      _ ≤ Real.sqrt (σ ^ 2 * fStar) := Real.sqrt_le_sqrt hds
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ.le]
  have hpred : σ * Real.sqrt b + Real.sqrt d ≤ 2 * σ * Real.sqrt fStar := by
    have hroot := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hbf.trans hfs)) hσ.le
    linarith only [hroot, hdroot]
  have hscale : σ * Real.sqrt fStar * Real.sqrt (f / g) ≤ ε * fStar := by
    calc
      _ ≤ σ * Real.sqrt fStar * Real.sqrt (fStar / g) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hfs hg.le))
          (mul_nonneg hσ.le (Real.sqrt_nonneg _))
      _ = _ := by
        rw [Real.sqrt_div hs, hε]
        calc
          _ = ε * (Real.sqrt fStar ^ 2) := by field_simp [Real.sqrt_ne_zero'.2 hg]
          _ = _ := by rw [Real.sq_sqrt hs]
  have hterm (j) : |z j| ≤ 2 * P * (4 + H) * ε * fStar := by
    have hproj : Real.sqrt (v j) ≤ H * Real.sqrt (f / g) := calc
      _ ≤ Real.sqrt (H ^ 2 * (f / g)) := Real.sqrt_le_sqrt (hv j)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hH]
    have henergy : 4 * Real.sqrt a + Real.sqrt (v j) ≤ (4 + H) * Real.sqrt (f / g) := by
      have := Real.sqrt_le_sqrt ha
      nlinarith only [this, hproj]
    have hpred' := mul_le_mul_of_nonneg_left hpred hP
    have hb' : 0 ≤ (2 * P * σ * Real.sqrt fStar) := by positivity
    calc
      _ ≤ P * (σ * Real.sqrt b + Real.sqrt d) * (4 * Real.sqrt a + Real.sqrt (v j)) := hz j
      _ ≤ (2 * P * σ * Real.sqrt fStar) * ((4 + H) * Real.sqrt (f / g)) := by
        apply mul_le_mul _ henergy (by positivity) hb'
        convert hpred' using 1; ring
      _ = (2 * P * (4 + H)) * (σ * Real.sqrt fStar * Real.sqrt (f / g)) := by ring
      _ ≤ 2 * P * (4 + H) * ε * fStar := by
        rw [mul_assoc (2 * P * (4 + H))]
        exact mul_le_mul_of_nonneg_left hscale (by positivity)
  change |z 0| + |z 1| + |z 2| ≤ 6 * P * (4 + H) * ε * fStar
  linarith only [hterm 0, hterm 1, hterm 2]

/-- The factor `g` apportions the available error budget to the two energies. -/
theorem cross_energy_budget {b g a overlap : ℝ} (hb : 0 ≤ b) (hg : 0 < g) (hg1 : g ≤ 1)
    (ha : 0 ≤ a) (ho : 0 ≤ overlap) :
    let f := b + g * (a + overlap)
    a ≤ f / g ∧ overlap + b ≤ f / g := by
  dsimp only
  constructor
  · apply (le_div_iff₀ hg).2
    nlinarith only [hb, mul_nonneg hg.le ho]
  · apply (le_div_iff₀ hg).2
    nlinarith only [mul_nonneg hg.le ha, mul_nonneg hb (sub_nonneg.mpr hg1)]

end Networks.Heat
