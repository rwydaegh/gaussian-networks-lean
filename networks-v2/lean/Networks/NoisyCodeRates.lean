import Networks.NoisyCode
import Networks.NoisyPathRates

/-!
The operational labels include zero. Their sizes agree with the rounded
covering and packing sizes.
-/

noncomputable section

namespace Networks.NoisyCode

open Letters.Packing

/-- The largest message index for the rounded message alphabet. -/
def messageMax (b n : ℕ) (R : ℝ) : ℕ := (size n (b + 1) (2 * R)).pred

/-- The largest compression label for a relay at rate `r`. -/
def labelMax (n : ℕ) (r : ℝ) : ℕ := (size n 1 (2 * r)).pred

theorem messageMax_add_one (b n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    messageMax b n R + 1 = size n (b + 1) (2 * R) :=
  Nat.succ_pred_eq_of_pos (size_pos n (b + 1) (by positivity))

theorem labelMax_add_one (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    labelMax n r + 1 = size n 1 (2 * r) :=
  Nat.succ_pred_eq_of_pos (size_pos n 1 (by positivity))

theorem message_card_le (b n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (Fintype.card (Fin (messageMax b n R + 1)) : ℝ) ≤
      Real.exp ((n : ℝ) * ((b : ℝ) + 1) * R) := by
  rw [messageMax_add_one b n hR]
  exact NoisyPath.message_card_le b n R

theorem label_card_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (Fintype.card (Fin (labelMax n r + 1)) : ℝ) ≤ Real.exp ((n : ℝ) * r) := by
  rw [labelMax_add_one n hr]
  exact NoisyPath.label_card_le n r

theorem label_card_lower (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp ((n : ℝ) * r - Real.log 2) ≤ (Fintype.card (Fin (labelMax n r + 1)) : ℝ) := by
  rw [labelMax_add_one n hr]
  exact NoisyPath.label_card_lower n hr

end Networks.NoisyCode
