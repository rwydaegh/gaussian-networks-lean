import Letters.RadialMoment
import Letters.Channel

/-! A uniform clipping bound for a single amplify-and-forward relay. -/

noncomputable section

namespace Networks.Gap

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.RadialMoment
open scoped RealInnerProductSpace

private theorem centered_norm_sq (n : ℕ) :
    Integrable (fun w : Space n => (‖w‖ ^ 2 - n) ^ 2) (stdGaussian (Space n)) ∧
      (∫ w : Space n, (‖w‖ ^ 2 - n) ^ 2 ∂stdGaussian (Space n)) = 2 * n := by
  let γ := stdGaussian (Space n)
  have hi₂ : Integrable (fun w : Space n => ‖w‖ ^ 2) γ :=
    integrable_norm_moment (Space n) 1
  have hi₄ : Integrable (fun w : Space n => ‖w‖ ^ 4) γ :=
    integrable_norm_moment (Space n) 2
  have h₂ : (∫ w : Space n, ‖w‖ ^ 2 ∂γ) = n := by
    simpa [γ, Space, radial_succ, radial] using gaussian_norm_moment (Space n) 1
  have h₄ : (∫ w : Space n, ‖w‖ ^ 4 ∂γ) = n * (n + 2) := by
    simpa [γ, Space, radial_succ, radial, Finset.prod_range_succ] using
      gaussian_norm_moment (Space n) 2
  have he : (fun w : Space n => (‖w‖ ^ 2 - n) ^ 2) =
      fun w => ‖w‖ ^ 4 - 2 * (n : ℝ) * ‖w‖ ^ 2 + (n : ℝ) ^ 2 := by
    funext w
    ring
  rw [he]
  have hiTerm : Integrable (fun w : Space n => 2 * (n : ℝ) * ‖w‖ ^ 2) γ :=
    hi₂.const_mul _
  refine ⟨(hi₄.sub hiTerm).add (integrable_const _), ?_⟩
  change (∫ w : Space n, ‖w‖ ^ 4 - 2 * (n : ℝ) * ‖w‖ ^ 2 + (n : ℝ) ^ 2 ∂γ) = _
  have hsub : (∫ w : Space n, ‖w‖ ^ 4 - 2 * (n : ℝ) * ‖w‖ ^ 2 ∂γ) =
      (∫ w : Space n, ‖w‖ ^ 4 ∂γ) -
        (∫ w : Space n, 2 * (n : ℝ) * ‖w‖ ^ 2 ∂γ) :=
    integral_sub hi₄ hiTerm
  calc
    _ = (∫ w : Space n, ‖w‖ ^ 4 - 2 * (n : ℝ) * ‖w‖ ^ 2 ∂γ) +
        (∫ _ : Space n, (n : ℝ)^2 ∂γ) :=
      integral_add (hi₄.sub hiTerm) (integrable_const ((n : ℝ) ^ 2))
    _ = _ := by
      rw [hsub, integral_const_mul, h₂, h₄, integral_const]
      have hγ : γ.real Set.univ = 1 := by simp [γ]
      rw [hγ, one_smul]
      ring

/-- At every word with energy at most the length, a relay's half-gain
transmission exceeds that energy ceiling with probability at most 6/n. -/
theorem single_bank_clip {n : ℕ} (hn : 0 < n) (x : Space n) (hx : ‖x‖ ^ 2 ≤ (n : ℝ)) :
    (stdGaussian (Space n)).real
      {w | ¬ ‖(1 / 2 : ℝ) • (x + w)‖ ^ 2 ≤ (n : ℝ)} ≤ 6 / n := by
  let γ := stdGaussian (Space n)
  let A : Set (Space n) := {w | 2 * (n : ℝ) < ‖w‖ ^ 2}
  let B : Set (Space n) := {w | (n : ℝ) / 2 < ⟪w, x⟫}
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : {w | ¬ ‖(1 / 2 : ℝ) • (x + w)‖ ^ 2 ≤ (n : ℝ)} ⊆ A ∪ B := by
    intro w hw
    by_contra ht
    have hA : ‖w‖ ^ 2 ≤ 2 * (n : ℝ) := le_of_not_gt (fun h => ht (Or.inl h))
    have hB : ⟪w, x⟫ ≤ (n : ℝ) / 2 := le_of_not_gt (fun h => ht (Or.inr h))
    apply hw
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_pow, norm_add_sq_real, real_inner_comm w x]
    linarith
  have hA : γ.real A ≤ 2 / n := by
    obtain ⟨hi, hI⟩ := centered_norm_sq n
    have hsubA : A ⊆ {w | (n : ℝ)^2 ≤ (‖w‖^2 - n)^2} := by
      intro w hw
      change 2 * (n : ℝ) < ‖w‖ ^ 2 at hw
      exact pow_le_pow_left₀ hnR.le (by linarith) 2
    have h := mul_meas_ge_le_integral_of_nonneg (μ := γ)
      (ae_of_all _ fun w => sq_nonneg (‖w‖ ^ 2 - (n : ℝ))) hi ((n : ℝ)^2)
    rw [hI] at h
    apply (le_div_iff₀ hnR).2
    have h' := mul_le_mul_of_nonneg_left (measureReal_mono (μ := γ) hsubA)
      (sq_nonneg (n : ℝ))
    apply le_of_mul_le_mul_left _ hnR
    calc
      _ = (n : ℝ)^2 * γ.real A := by ring
      _ ≤ 2 * n := h'.trans h
      _ = _ := by ring
  have hB : γ.real B ≤ 4 / n := by
    obtain ⟨hi, hI⟩ := projection_moment x 2
    have hsubB : B ⊆ {w | ((n : ℝ)/2)^2 ≤ ⟪w, x⟫ ^ 2} := by
      intro w hw
      change (n : ℝ) / 2 < ⟪w, x⟫ at hw
      exact pow_le_pow_left₀ (by positivity) hw.le 2
    have h := mul_meas_ge_le_integral_of_nonneg (μ := γ)
      (ae_of_all _ fun w => sq_nonneg ⟪w, x⟫) hi (((n : ℝ)/2)^2)
    rw [hI, show Truncation.gaussian 2 = 1 by norm_num [Truncation.gaussian], mul_one] at h
    apply (le_div_iff₀ hnR).2
    have h' := mul_le_mul_of_nonneg_left (measureReal_mono (μ := γ) hsubB)
      (sq_nonneg ((n : ℝ)/2))
    apply le_of_mul_le_mul_left _ hnR
    calc
      _ = 4 * (((n : ℝ)/2)^2 * γ.real B) := by ring
      _ ≤ 4 * (n : ℝ) := mul_le_mul_of_nonneg_left ((h'.trans h).trans hx) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ γ.real (A ∪ B) := measureReal_mono hsub
    _ ≤ γ.real A + γ.real B := measureReal_union_le _ _
    _ ≤ 6 / n := (add_le_add hA hB).trans (by ring_nf; rfl)

end Networks.Gap
