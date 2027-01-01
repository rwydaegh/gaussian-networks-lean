import Networks.MatrixRankGram
import Networks.MatrixClockBoth

/-! Read a dyadic digit from the compressed block Gram matrices. -/

noncomputable section

namespace Networks.MatrixRank

open Matrix Capacity.Edge Networks.MatrixClock
open scoped BigOperators Matrix Matrix.Norms.Frobenius

variable {N k : ℕ}

/-- Root trace comparison from the entrywise source rows and the range row. -/
theorem root_rank_of_rows (Y : MatrixClock.Row N) (Fraw F R : Mat N) (hF : IsProjection F)
    (hR : IsProjection R) {e : ℝ} (he : 0 ≤ e)
    (hs : ∀ s t, ‖blockAt (Yᴴ * Y - fromBlocks Fraw 0 0 Fraw) s t‖ ≤ e)
    (ht : ‖Y * Yᴴ - R‖ ≤ e) (hc : ‖Fraw - F‖ ≤ e) :
    |R.trace - 2 * F.trace| ≤ 64 * e ^ 2 := by
  have h₀ := norm_le_two_of_blocks _ he hs
  have h₁ : ‖fromBlocks Fraw 0 0 Fraw - fromBlocks F 0 0 F‖ ≤ 2 * e := by
    apply norm_le_two_of_blocks _ he
    intro s t
    fin_cases s <;> fin_cases t
    · exact hc
    · change ‖(0 : Mat N) - 0‖ ≤ e
      simpa using he
    · change ‖(0 : Mat N) - 0‖ ≤ e
      simpa using he
    · exact hc
  have hS : ‖Yᴴ * Y - fromBlocks F 0 0 F‖ ≤ 4 * e := by
    have h := (norm_sub_le_norm_sub_add_norm_sub (Yᴴ * Y) (fromBlocks Fraw 0 0 Fraw)
      (fromBlocks F 0 0 F)).trans (add_le_add h₀ h₁)
    linarith only [h]
  have hT : ‖Y * Yᴴ - R‖ ≤ 4 * e := by linarith only [ht, he]
  exact (MatrixPay.clocks_root_rank Y F R hF hR (by positivity) hS hT).trans_eq (by ring)

/-- The rank recurrence through a digit, with the bit positions indexed by
`Fin k` and the fraction positions by `Fin (k+1)`. -/
theorem fin_digit_rank (F : Fin (k + 1) → Mat N) (T : Fin k → Mat N) (G : Mat N)
    (B : Fin k → DoubleMat N) (Y : MatrixClock.Row N) (hF : ∀ r, IsProjection (F r))
    (hT : ∀ r, IsProjection (T r)) (hG : IsProjection G) {e : ℝ} (he : 0 ≤ e)
    (hsource : ∀ r, ‖(B r)ᴴ * B r - fromBlocks (F r.castSucc) 0 0 (F r.castSucc)‖ ≤ e)
    (hrange : ∀ r, ‖B r * (B r)ᴴ - fromBlocks (T r) 0 0 (F r.succ)‖ ≤ e)
    (hYsource : ‖Yᴴ * Y - fromBlocks G 0 0 G‖ ≤ e)
    (hYrange : ‖Y * Yᴴ - F (Fin.last k)‖ ≤ e) :
    |(2 : ℝ) ^ k * (F 0).trace - (∑ r : Fin k, (2 : ℝ) ^ (k - 1 - r.val) * (T r).trace) -
      2 * G.trace| ≤ 4 * (2 : ℝ) ^ k * e ^ 2 := by
  let F' : ℕ → Mat N := fun r => if hr : r < k + 1 then F ⟨r, hr⟩ else 0
  let T' : ℕ → Mat N := fun r => if hr : r < k then T ⟨r, hr⟩ else 0
  let B' : ℕ → DoubleMat N := fun r => if hr : r < k then B ⟨r, hr⟩ else 0
  have hf r (hr : r ≤ k) : IsProjection (F' r) := by
    simp only [F', dite_eq_left (Nat.lt_succ_of_le hr)]
    exact hF _
  have ht r (hr : r < k) : IsProjection (T' r) := by simpa [T', hr] using hT ⟨r, hr⟩
  have hs r (hr : r < k) : ‖(B' r)ᴴ * B' r - fromBlocks (F' r) 0 0 (F' r)‖ ≤ e := by
    simpa only [B', F', dite_eq_left hr, dite_eq_left (Nat.lt_succ_of_lt hr), Fin.castSucc, Fin.castAdd, Fin.castLE] using hsource ⟨r, hr⟩
  have hR r (hr : r < k) : ‖B' r * (B' r)ᴴ - fromBlocks (T' r) 0 0 (F' (r + 1))‖ ≤ e := by
    simpa [B', T', F', hr, Nat.succ_lt_succ hr, Fin.succ] using hrange ⟨r, hr⟩
  have hY : ‖Y * Yᴴ - F' k‖ ≤ e := by simpa [F', Fin.last] using hYrange
  have h := MatrixPay.clocks_digit_rank k F' T' G B' Y hf ht hG he hs hR hYsource hY
  have hsum : (∑ r ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - r) * (T' r).trace) =
      ∑ r : Fin k, (2 : ℝ) ^ (k - 1 - r.val) * (T r).trace := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => by simp [T', r.isLt]
  simpa only [hsum, F', Nat.zero_lt_succ, dite_true, Fin.zero_eta] using h

end Networks.MatrixRank
