import Networks.MatrixReadBits
import Networks.Gram

/-! A clock cover transports the forbidden claim mass to the whole level. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
open Matrix Networks.MatrixClock

namespace Networks.MatrixForbidden

variable {N : ℕ}

theorem projection_norm_sq {G : Mat N} (hG : Capacity.Edge.IsProjection G) :
    ‖G‖ ^ 2 = G.trace := by
  rw [Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial, hG.1, hG.2]

private theorem cover_norm_le (L : ℕ) {G E E₀ J : Mat N}
    (hG : Capacity.Edge.IsProjection G) (hE : Capacity.Edge.IsProjection E)
    (hJ : Contraction J) {a b c : ℝ} (hb : 0 ≤ b)
    (hcover : ‖1 - ∑ i : Fin L, J ^ i.val * E₀ * Jᵀ ^ i.val‖ ≤ a)
    (hcomm : ‖J * G - G * J‖ ≤ b) (hchange : ‖E₀ - E‖ ≤ c) :
    ‖G‖ ≤ (L : ℝ) * ‖G * E‖ + (a + L * c + L ^ 2 * b) := by
  let T (i : Fin L) := J ^ i.val * E₀ * Jᵀ ^ i.val
  have hc := contraction_projection hG
  have he := contraction_projection hE
  have hterm (i : Fin L) : ‖G * T i‖ ≤ ‖G * E‖ + c + (L : ℝ) * b := by
    have hexpand : G * T i =
        ((G * J ^ i.val) * (E₀ - E)) * Jᵀ ^ i.val +
        ((G * J ^ i.val - J ^ i.val * G) * E) * Jᵀ ^ i.val +
        (J ^ i.val * (G * E)) * Jᵀ ^ i.val := by
      unfold T
      noncomm_ring
    have hp := MatrixReadBits.pow_intertwine hJ hJ hcomm i.val
    rw [norm_sub_rev] at hp
    have h₁ :
        ‖((G * J ^ i.val) * (E₀ - E)) * Jᵀ ^ i.val‖ ≤ c :=
      (mul_right_le (hJ.transpose.pow _) _).trans
        ((mul_left_le (hc.mul (hJ.pow _)) _).trans hchange)
    have h₂ : ‖((G * J ^ i.val - J ^ i.val * G) * E) * Jᵀ ^ i.val‖ ≤ (L : ℝ) * b :=
      (mul_right_le (hJ.transpose.pow _) _).trans ((mul_right_le he _).trans
        (hp.trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast i.isLt.le) hb)))
    have h₃ : ‖(J ^ i.val * (G * E)) * Jᵀ ^ i.val‖ ≤ ‖G * E‖ :=
      (mul_right_le (hJ.transpose.pow _) _).trans (mul_left_le (hJ.pow _) _)
    rw [hexpand]
    refine (norm_add_le _ _).trans ?_
    have hh := (norm_add_le
      (((G * J ^ i.val) * (E₀ - E)) * Jᵀ ^ i.val)
      (((G * J ^ i.val - J ^ i.val * G) * E) * Jᵀ ^ i.val)).trans (add_le_add h₁ h₂)
    linarith
  have hsplit : G = G * (1 - ∑ i, T i) + ∑ i, G * T i := by
    rw [mul_sub, ← Finset.mul_sum, mul_one, sub_add_cancel]
  have hfirst : ‖G * (1 - ∑ i, T i)‖ ≤ a := (mul_left_le hc _).trans hcover
  have hsecond : ‖∑ i, G * T i‖ ≤ (L : ℝ) * (‖G * E‖ + c + L * b) := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using (Finset.sum_le_sum fun i _ => hterm i :
      (∑ i : Fin L, ‖G * T i‖) ≤ ∑ _i : Fin L, (‖G * E‖ + c + (L : ℝ) * b))
  calc
    ‖G‖ ≤ ‖G * (1 - ∑ i, T i)‖ + ‖∑ i, G * T i‖ := by
      nth_rw 1 [hsplit]
      exact norm_add_le _ _
    _ ≤ _ := by linarith [add_le_add hfirst hsecond]

/-- Pull a set of orthogonal word blocks through the approximate cover.
The power error is at most quadratic in the number of slots. -/
theorem cover_trace_le (L : ℕ) {G E E₀ J : Mat N}
    (hG : Capacity.Edge.IsProjection G) (hE : Capacity.Edge.IsProjection E)
    (hGE : Capacity.Edge.IsProjection (G * E)) (hJ : Contraction J)
    {a b c : ℝ} (hb : 0 ≤ b)
    (hcover : ‖1 - ∑ i : Fin L, J ^ i.val * E₀ * Jᵀ ^ i.val‖ ≤ a)
    (hcomm : ‖J * G - G * J‖ ≤ b) (hchange : ‖E₀ - E‖ ≤ c) :
    G.trace ≤ 2 * ((L : ℝ) ^ 2 * (G * E).trace + (a + L * c + L ^ 2 * b) ^ 2) := by
  have hnorm := cover_norm_le L hG hE hJ hb hcover hcomm hchange
  have hsq := (sq_le_sq₀ (norm_nonneg G) ((norm_nonneg G).trans hnorm)).2 hnorm
  rw [projection_norm_sq hG] at hsq
  rw [← projection_norm_sq hGE]
  nlinarith [sq_nonneg ((L : ℝ) * ‖G * E‖ - (a + L * c + L ^ 2 * b))]

end Networks.MatrixForbidden
