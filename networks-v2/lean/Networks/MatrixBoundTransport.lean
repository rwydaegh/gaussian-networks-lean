import Networks.MatrixBound
import Networks.MatrixCross

/-! Polynomial amplification in the transport estimate for repaired bits. -/

noncomputable section

namespace Networks.MatrixBound

private def bitCount (d k n : ℕ) : ℕ := d * (k * (n + 1))

private theorem poly_bitCount (d k : ℕ) : Poly (fun n => (bitCount d k n : ℝ)) := by
  have hd := Poly.const (d : ℝ) (Nat.cast_nonneg d)
  have hk := Poly.const (k : ℝ) (Nat.cast_nonneg k)
  have h₁ := Poly.natCast.add (Poly.const 1 (by norm_num))
  simpa only [bitCount, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hd.mul (hk.mul h₁)

private theorem poly_repair (d k : ℕ) :
    Poly (fun n => MatrixRepair.repairFactor (bitCount d k n)) := by
  have hm := (poly_bitCount d k).add (Poly.const 1 (by norm_num))
  have h := (Poly.const 4 (by norm_num)).add ((Poly.const 1700 (by norm_num)).mul (hm.pow 2))
  simpa only [MatrixRepair.repairFactor, Nat.cast_add, Nat.cast_one] using h

private def transportCoefficient (d k : ℕ) (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  (4 * (n : ℝ) + 4) * 400 +
    2 * (MatrixRepair.repairFactor (bitCount d k n) * A n +
      256 * MatrixRepair.repairFactor (bitCount d k (n + 1)) * A (n + 1))

private theorem poly_transportCoefficient (d k : ℕ) {A : ℕ → ℝ} (hA : Poly A) :
    Poly (transportCoefficient d k A) := by
  have hp := ((Poly.const 4 (by norm_num)).mul Poly.natCast).add (Poly.const 4 (by norm_num))
  have hpin := hp.mul (Poly.const 400 (by norm_num))
  have hnow := (poly_repair d k).mul hA
  have hnext := ((Poly.const 256 (by norm_num)).mul (poly_repair d k).shift).mul hA.shift
  exact hpin.add ((Poly.const 2 (by norm_num)).mul (hnow.add hnext))

/-- The sum of the squared Gram and bit-intertwining errors has polynomial
amplification after the common `256^(2*n)` growth is factored out. -/
theorem exists_transport_envelope (d k : ℕ) {A : ℕ → ℝ} (hA : Poly A)
    (budget : ℕ → ℝ → ℝ)
    (hbudget : ∀ n δ, 0 ≤ δ →
      0 ≤ budget n δ ∧
      budget n δ ≤ (4 * (n : ℝ) + 4) * (400 * (2 : ℝ) ^ n * δ) +
        2 * (MatrixRepair.repairFactor (d * (k * (n + 1))) * (A n * (256 : ℝ) ^ n * δ) +
          MatrixRepair.repairFactor (d * (k * (n + 2))) *
            (A (n + 1) * (256 : ℝ) ^ (n + 1) * δ))) :
    ∃ B, Poly B ∧ ∀ n δ, 0 ≤ δ →
      16 * (102 * (2 : ℝ) ^ n * δ) ^ 2 + 128 * (d * (k * (n + 1)) : ℕ) * (budget n δ) ^ 2 ≤
        B n * (256 : ℝ) ^ (2 * n) * δ ^ 2 := by
  let P := transportCoefficient d k A
  have hP : Poly P := poly_transportCoefficient d k hA
  let B (n : ℕ) : ℝ := 16 * 102 ^ 2 + 128 * (bitCount d k n : ℝ) * (P n) ^ 2
  have hB : Poly B := (Poly.const (16 * 102 ^ 2) (by positivity)).add
    (((Poly.const 128 (by norm_num)).mul (poly_bitCount d k)).mul (hP.pow 2))
  refine ⟨B, hB, fun n δ hδ => ?_⟩
  let scale : ℝ := (256 : ℝ) ^ n * δ
  have hpow : (2 : ℝ) ^ n ≤ (256 : ℝ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hgram : 102 * (2 : ℝ) ^ n * δ ≤ 102 * scale := by
    dsimp [scale]
    calc
      _ ≤ 102 * (256 : ℝ) ^ n * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hδ
      _ = _ := by ring
  obtain ⟨he₀, he₁⟩ := hbudget n δ hδ
  have hbit : budget n δ ≤ P n * scale := by
    have hpin : 400 * (2 : ℝ) ^ n * δ ≤ 400 * (256 : ℝ) ^ n * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hδ
    have hmul := mul_le_mul_of_nonneg_left hpin (show 0 ≤ 4 * (n : ℝ) + 4 by positivity)
    refine he₁.trans (add_le_add_left hmul _ |>.trans_eq ?_)
    dsimp [P, scale, transportCoefficient, bitCount]
    rw [pow_succ (256 : ℝ) n]
    ring
  have hgram₂ := pow_le_pow_left₀ (show 0 ≤ 102 * (2 : ℝ) ^ n * δ by positivity) hgram 2
  have hbit₂ := pow_le_pow_left₀ he₀ hbit 2
  calc
    _ ≤ 16 * (102 * scale) ^ 2 + 128 * (bitCount d k n : ℝ) * (P n * scale) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hgram₂ (by norm_num))
        (mul_le_mul_of_nonneg_left hbit₂ (by positivity))
    _ = _ := by
      dsimp [B, scale]
      rw [Nat.mul_comm 2 n, pow_mul (256 : ℝ) n 2]
      ring


/-- The actual repaired-bit transport budget satisfies the polynomial envelope. -/
theorem exists_bit_transport_envelope (d k : ℕ) {A : ℕ → ℝ} (hA : Poly A) :
    ∃ B, Poly B ∧ ∀ n δ, 0 ≤ δ →
      16 * (102 * (2 : ℝ) ^ n * δ) ^ 2 + 128 * (d * (k * (n + 1)) : ℕ) *
        (MatrixCross.bitTransportBudget d k n δ (A n * (256 : ℝ) ^ n * δ)
          (A (n + 1) * (256 : ℝ) ^ (n + 1) * δ)) ^ 2 ≤
        B n * (256 : ℝ) ^ (2 * n) * δ ^ 2 := by
  refine exists_transport_envelope d k hA
    (fun n δ => MatrixCross.bitTransportBudget d k n δ (A n * (256 : ℝ) ^ n * δ)
      (A (n + 1) * (256 : ℝ) ^ (n + 1) * δ)) ?_
  intro n δ hδ
  have hAn := hA.nonneg n
  have hAn' := hA.nonneg (n + 1)
  exact ⟨MatrixCross.bitTransportBudget_nonneg hδ (by positivity) (by positivity),
    by simp only [MatrixCross.bitTransportBudget, MatrixCross.pinTransportBudget,
      MatrixGlobal.levelError, mul_assoc, le_refl]⟩

end Networks.MatrixBound

#print axioms Networks.MatrixBound.exists_transport_envelope

#print axioms Networks.MatrixBound.exists_bit_transport_envelope
