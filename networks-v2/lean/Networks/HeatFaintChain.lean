import Networks.HeatFaintSmooth

/-! The divergence of the weak observation and the retained auxiliary
observation, from the marginal and full-power joint divergences. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The retained auxiliary observation is given first here. Swapping the
two coordinates puts the weak observation first for the Gaussian mean bound. -/
theorem faint_joint_kl_le (μ ν : Measure (Space n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel (Space n) (Space n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (m : Space n → Space n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hη : ∀ y, η y = multivariateGaussian (m y) H)
    (hnorm : ‖H‖ ≤ 4) {s : ℝ} (hs : 0 ≤ s) (hs6 : s ≤ 1 / 6) :
    let K := faintGainKernel (1 - 3 * s) (Real.sqrt s)
    klDiv ((μ ⊗ₘ (K ∘ₖ κ)).map Prod.swap) ((ν ⊗ₘ (K ∘ₖ η)).map Prod.swap) ≤
      klDiv μ ν + ENNReal.ofReal (8 * s) * klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  intro K
  have hv : 0 < 1 - 3 * s := by linarith
  have hscale : Real.sqrt s ^ 2 * ‖H‖ / (1 - 3 * s) ≤ 8 * s := by
    rw [Real.sq_sqrt hs, div_le_iff₀ hv]
    have h₁ := mul_le_mul_of_nonneg_left hnorm hs
    have h₂ : (1 / 2 : ℝ) ≤ 1 - 3 * s := by linarith
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8 * s by positivity)
    linarith
  calc
    _ ≤ klDiv (μ ⊗ₘ (K ∘ₖ κ)) (ν ⊗ₘ (K ∘ₖ η)) :=
      klDiv_map_le _ _ (by fun_prop)
    _ ≤ klDiv μ ν + ENNReal.ofReal (Real.sqrt s ^ 2 * ‖H‖ / (1 - 3 * s)) *
        klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) :=
      klDiv_compProd_scaled_gaussian_le μ ν κ η m hH hη _ hv
    _ ≤ _ := by gcongr

/-- Plug the two available entropy budgets into the joint bound. -/
theorem faint_joint_kl_budget (μ ν : Measure (Space n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel (Space n) (Space n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (m : Space n → Space n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hη : ∀ y, η y = multivariateGaussian (m y) H)
    (hnorm : ‖H‖ ≤ 4) {s : ℝ} (hs : 0 ≤ s) (hs6 : s ≤ 1 / 6)
    {d w e D C : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hMarginal : klDiv μ ν ≤ ENNReal.ofReal (d + 2 * w))
    (hJoint : klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ ENNReal.ofReal (C * (d + w + e + D))) :
    let K := faintGainKernel (1 - 3 * s) (Real.sqrt s)
    klDiv ((μ ⊗ₘ (K ∘ₖ κ)).map Prod.swap) ((ν ⊗ₘ (K ∘ₖ η)).map Prod.swap) ≤
      ENNReal.ofReal ((2 + 8 * C) * (d + w + s * e + D)) := by
  intro K
  refine (faint_joint_kl_le μ ν κ η m hH hη hnorm hs hs6).trans ?_
  calc
    _ ≤ ENNReal.ofReal (d + 2 * w) + ENNReal.ofReal (8 * s) *
        ENNReal.ofReal (C * (d + w + e + D)) := by gcongr
    _ = ENNReal.ofReal (d + 2 * w + 8 * s * (C * (d + w + e + D))) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * s),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ d + 2 * w) (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hbase : d + 2 * w ≤ 2 * (d + w + s * e + D) := by
        have hse := mul_nonneg hs he
        linarith
      have hscale : s * (d + w + e + D) ≤ d + w + s * e + D := by
        have h₁ := mul_le_mul_of_nonneg_right (show s ≤ 1 by linarith)
          (show 0 ≤ d + w + D by positivity)
        linarith
      have hterm := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 8 * C by positivity)
      linarith only [hbase, hterm]

end Networks.Heat
