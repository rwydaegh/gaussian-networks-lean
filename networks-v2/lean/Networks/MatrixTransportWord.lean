import Networks.MatrixRepairDigit
import Networks.MatrixTransport
import Networks.MatrixCross

/-! Prefix transport between two repaired word partitions. -/

noncomputable section

namespace Networks.MatrixTransport

open Matrix MatrixBlocks MatrixClock MatrixRepair MatrixTruncate MatrixWord
open scoped BigOperators Matrix Matrix.Norms.Frobenius

variable {N N' d k n : ℕ}
variable {X : Fin (d * (k * (n + 1))) → Mat N} {E : Mat N} {e : ℝ}
variable {X' : Fin (d * (k * (n + 2))) → Mat N'} {E' : Mat N'} {e' : ℝ}

/-- A bound for the prefix masses of two repaired levels in the actual level
coordinates. There is one contribution per prefix bit. -/
theorem word_transport (r : Rounded X E e) (r' : Rounded X' E' e')
    (M : Matrix (Fin N) (Fin N' ⊕ Fin N') ℝ) (hM : opNorm M ≤ Real.sqrt 2)
    {eG eB : ℝ} (hsource : ‖Mᴴ * M - 1‖ ≤ eG) (hrange : ‖M * Mᴴ - 1‖ ≤ eG)
    (hbit : ∀ i, ‖r.bits i * M - M * fromBlocks (r'.bits (prefixIndex d k (n + 1) i)) 0 0
      (r'.bits (prefixIndex d k (n + 1) i))‖ ≤ eB) :
    (∑ w : Word d k (n + 1), |(r.wordPartition.proj w).trace -
      2 * ∑ a : Digit d k, (r'.wordPartition.proj (append w a)).trace|) ≤
      16 * eG ^ 2 + 128 * (d * (k * (n + 1)) : ℕ) * eB ^ 2 := by
  let P := r.wordPartition
  let Q := r'.wordPartition
  let I := Fin (d * (k * (n + 1)))
  let L : I → Mat N := r.bits
  let R : I → Mat N' := fun i => r'.bits (prefixIndex d k (n + 1) i)
  let b : I → Word d k (n + 1) → Bool := fun i w => encode w i
  let eqv : Word d k (n + 1) × Digit d k ≃ Word d k (n + 2) := (splitLast (n := n + 1)).symm
  have hP : P.unit = 1 := r.wordPartition_unit
  have hQ : Q.unit = 1 := r'.wordPartition_unit
  have hl i w : P.proj w * L i = bitScalar (b i w) • P.proj w := by
    have hb := congrArg Matrix.transpose (r.wordPartition_bit i w)
    simpa only [transpose_mul, transpose_smul, (r.bit_projection i).1,
      (P.isProjection w).1, P, L, b] using hb
  have hr i w a : R i * Q.proj (eqv (w, a)) = bitScalar (b i w) • Q.proj (eqv (w, a)) := by
    have hw : encode (append w a) (prefixIndex d k (n + 1) i) = b i w := by
      rw [← encode_prefix, prefix_append]
    change R i * Q.proj (append w a) = _
    rw [← hw]
    exact r'.wordPartition_bit (prefixIndex d k (n + 1) i) (append w a)
  have hsep (w v : Word d k (n + 1)) (h : w ≠ v) : ∃ i, b i w ≠ b i v := by
    by_contra hn
    push Not at hn
    exact h ((MatrixWord.equiv d k (n + 1)).injective (funext hn))
  have h := sum_abs_extension_trace_le P Q eqv M hM
    (by rw [hP, Matrix.one_mul]) (by rw [hQ, fromBlocks_one, Matrix.mul_one]) L R b hl hr hsep
  have hs : ‖Mᴴ * M - 1‖ ^ 2 ≤ eG ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hsource)).mpr hsource
  have ht : ‖M * Mᴴ - 1‖ ^ 2 ≤ eG ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hrange)).mpr hrange
  have hb : (∑ i, ‖L i * M - M * fromBlocks (R i) 0 0 (R i)‖ ^ 2) ≤
      (d * (k * (n + 1)) : ℕ) * eB ^ 2 := by
    calc
      _ ≤ ∑ _i : I, eB ^ 2 := Finset.sum_le_sum fun i _ =>
        (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hbit i))).mpr (hbit i)
      _ = _ := by simp [I, nsmul_eq_mul]
  rw [hP, hQ, fromBlocks_one, Real.sq_sqrt (by norm_num)] at h
  change (∑ w, |(P.proj w).trace - 2 * ∑ a, (Q.proj (eqv (w, a))).trace|) ≤ _
  linarith only [h, hs, ht, hb]

#print axioms word_transport

/-- Convert the trace envelope to masses with one common ambient divisor. -/
theorem word_transport_normalize (r : Rounded X E e) (r' : Rounded X' E' e')
    (ambient : ℕ) {cost : ℝ}
    (h : (∑ w : Word d k (n + 1), |(r.wordPartition.proj w).trace -
      2 * ∑ a : Digit d k, (r'.wordPartition.proj (append w a)).trace|) ≤ cost) :
    (∑ w : Word d k (n + 1), |(r.wordPartition.proj w).trace / ambient -
      2 * ∑ a : Digit d k, (r'.wordPartition.proj (append w a)).trace / ambient|) ≤ cost / ambient := by
  have hw (w : Word d k (n + 1)) :
      |(r.wordPartition.proj w).trace / ambient -
          2 * ∑ a : Digit d k, (r'.wordPartition.proj (append w a)).trace / ambient| =
        |(r.wordPartition.proj w).trace -
          2 * ∑ a : Digit d k, (r'.wordPartition.proj (append w a)).trace| / ambient := by
    rw [← Finset.sum_div, ← mul_div_assoc, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (ambient : ℝ))]
  simp_rw [hw, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right h (by positivity)

section ClockLevels

open Networks.MatrixCross Networks.MatrixProgram

variable {Qtype ι κ : Type} [Fintype Qtype] [Fintype ι] [Fintype κ]
variable {p : Fixed Qtype ι κ} {types : ι → MatrixGlobal.LetterKind} {period : ℕ}
variable {x : MatrixRank.Assignment N d k Qtype ι κ}
variable {C : MatrixGlobal.RoundedClock (MatrixRank.globalAssignment x)
    (MatrixGlobal.error p types period (MatrixRank.globalAssignment x))}

/-- Use the Gram estimates of the actual coordinate row and normalize by
its original ambient space. The bit budget retains its individual prefix indices. -/
theorem word_transport_of_levels (pins : MatrixRank.Pins d k ι)
    (M : RankLevel p types period x C n) (M' : RankLevel p types period x C (n + 1))
    {Y : Fin (d * (k * (n + 1))) → Mat M.c.dim} {S : Mat M.c.dim} {f : ℝ}
    {Y' : Fin (d * (k * (n + 2))) → Mat M'.c.dim} {S' : Mat M'.c.dim} {f' : ℝ}
    (r : Rounded Y S f) (r' : Rounded Y' S' f') {eB : ℝ}
    (hbit : ∀ i, ‖r.bits i * rowAt M M' - rowAt M M' *
      fromBlocks (r'.bits (prefixIndex d k (n + 1) i)) 0 0
        (r'.bits (prefixIndex d k (n + 1) i))‖ ≤ eB) :
    let δ := MatrixRank.error pins p types period x
    (∑ w : Word d k (n + 1), |(r.wordPartition.proj w).trace / N -
      2 * ∑ a : Digit d k, (r'.wordPartition.proj (append w a)).trace / N|) ≤
      (16 * (102 * (2 : ℝ) ^ n * δ) ^ 2 + 128 * (d * (k * (n + 1)) : ℕ) * eB ^ 2) / N := by
  let δ := MatrixRank.error pins p types period x
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have he : levelGramBudget (6 * δ) n ≤ 102 * (2 : ℝ) ^ n * δ := by
    unfold levelGramBudget
    rw [pow_add]
    have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hδ]
  have hG := rowAt_norm_grams pins M M'
  exact word_transport_normalize r r' N
    (word_transport r r' (rowAt M M') hG.1 (hG.2.1.trans he) (hG.2.2.trans he) hbit)

/-- The ambient pin rows, clock Gram rows and local repair bounds imply the
normalized prefix transport estimate for the actual repaired words. -/
theorem ambient_word_transport (pins : MatrixRank.Pins d k ι) (hpin : pins.Valid types)
    (hx : (MatrixRank.system pins p types period).Valid x)
    (M : RankLevel p types period x C n) (M' : RankLevel p types period x C (n + 1))
    {S : Mat M.c.dim} {S' : Mat M'.c.dim} {f f' : ℝ}
    (r : Rounded (MatrixCross.bits pins (n + 1) M.model.X) S f)
    (r' : Rounded (MatrixCross.bits pins (n + 2) M'.model.X) S' f') :
    let δ := MatrixRank.error pins p types period x
    (∑ w : Word d k (n + 1), |(r.wordPartition.proj w).trace / N -
      2 * ∑ a : Digit d k, (r'.wordPartition.proj (append w a)).trace / N|) ≤
      (16 * (102 * (2 : ℝ) ^ n * δ) ^ 2 +
        128 * (d * (k * (n + 1)) : ℕ) * (bitTransportBudget d k n δ f f') ^ 2) / N :=
  word_transport_of_levels pins M M' r r' (rounded_bits_intertwine pins hpin hx M M' r r')

#print axioms ambient_word_transport

end ClockLevels

end Networks.MatrixTransport
