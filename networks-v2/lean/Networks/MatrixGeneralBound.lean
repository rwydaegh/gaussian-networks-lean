import Networks.MatrixBound

/-! Absorb a polynomial clock amplification into a fixed exponential base. -/

noncomputable section

namespace Networks.MatrixBound.Poly

/-- A fixed polynomial factor multiplying `256^n` fits within `512^(n+1)`,
with one constant for all levels. -/
theorem exp {f : ℕ → ℝ} (hf : Poly f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, f n * (256 : ℝ) ^ n ≤ C * 512 ^ (n + 1) := by
  obtain ⟨_, A, hA, p, hf⟩ := hf
  let a (m : ℕ) : ℝ := (m : ℝ) ^ p * (1 / 2 : ℝ) ^ m
  have ha : Summable a := summable_pow_mul_geometric_of_norm_lt_one p (by norm_num [Real.norm_eq_abs])
  have ha₀ (m : ℕ) : 0 ≤ a m := by dsimp [a]; positivity
  let K := ∑' m, a m
  have hK : 0 ≤ K := tsum_nonneg ha₀
  refine ⟨A * K / 256, by positivity, fun n => ?_⟩
  have hterm : a (n + 1) ≤ K := by
    simpa only [Finset.sum_singleton] using ha.sum_le_tsum {n + 1} (fun m _ => ha₀ m)
  have hbound : f n * (1 / 2 : ℝ) ^ (n + 1) ≤ A * K := by
    calc
      _ ≤ (A * ((n : ℝ) + 1) ^ p) * (1 / 2 : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (hf n) (by positivity)
      _ = A * a (n + 1) := by simp only [a, Nat.cast_add, Nat.cast_one, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm hA
  have hscale : (1 / 2 : ℝ) ^ (n + 1) * (512 : ℝ) ^ (n + 1) = (256 : ℝ) ^ (n + 1) := by
    rw [← mul_pow]
    norm_num
  calc
    f n * (256 : ℝ) ^ n = (f n * (1 / 2 : ℝ) ^ (n + 1)) * (512 : ℝ) ^ (n + 1) / 256 := by
      rw [mul_assoc, hscale, pow_succ (256 : ℝ) n]
      ring
    _ ≤ (A * K) * (512 : ℝ) ^ (n + 1) / 256 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbound (by positivity)) (by norm_num)
    _ = _ := by ring

end Networks.MatrixBound.Poly

#print axioms Networks.MatrixBound.Poly.exp
