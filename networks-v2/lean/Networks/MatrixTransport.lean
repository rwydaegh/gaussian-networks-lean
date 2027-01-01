import Networks.MatrixTransportGram
import Networks.MatrixBlocks
import Networks.MatrixTransportPrefix

/-! Prefix mass transport from rectangular Gram and bit intertwining errors. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix Networks.MatrixBlocks

namespace Networks.MatrixTransport

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
variable [DecidableEq ι] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
private theorem select_pinch (P : Partition ι m) (Q : Partition ι n) (M : Matrix m n ℝ)
    (s : Finset ι) : P.select s * pinch P Q M = pinch P Q M * Q.select s := by
  simp only [pinch, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [block]
  rw [← Matrix.mul_assoc (P.select s) (P.proj i * M) (Q.proj i),
    ← Matrix.mul_assoc (P.select s) (P.proj i) M, P.select_mul_proj,
    Matrix.mul_assoc (P.proj i * M) (Q.proj i) (Q.select s), Q.proj_mul_select]
  by_cases hi : i ∈ s <;> simp [hi]

omit [DecidableEq m] in
private theorem unit_mul_select (P : Partition ι m) (s : Finset ι) :
    P.unit * P.select s = P.select s := by
  simp only [Partition.select, Matrix.mul_sum, Partition.unit_mul_proj]

private theorem select_trace_error (P : Partition ι m) (Q : Partition ι n) (M : Matrix m n ℝ)
    (s : Finset ι) {K : ℝ} (hK : opNorm M ≤ K) :
    |(P.select s).trace - (Q.select s).trace| ≤
      4 * (‖Mᴴ * M - Q.unit‖ ^ 2 + ‖M * Mᴴ - P.unit‖ ^ 2) +
        32 * K ^ 2 * ‖M - pinch P Q M‖ ^ 2 := by
  let D := M - pinch P Q M
  let X := P.select s
  let Y := Q.select s
  let B := X * M * Y
  let a := ‖Mᴴ * M - Q.unit‖
  let b := ‖M * Mᴴ - P.unit‖
  let e := ‖D‖
  have hK0 : 0 ≤ K := (opNorm_nonneg _).trans hK
  have hX := P.select_isProjection s
  have hY := Q.select_isProjection s
  have hmask : X * M - M * Y = X * D - D * Y := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul]
    rw [show X * pinch P Q M = pinch P Q M * Y from select_pinch P Q M s]
    abel
  have hleak : ‖X * M - M * Y‖ ≤ 2 * e := by
    rw [hmask, two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (projection_mul_left_le X D hX) (projection_mul_right_le D Y hY))
  have hprod : opNorm M * ‖X * M - M * Y‖ ≤ K * (2 * e) :=
    mul_le_mul hK hleak (norm_nonneg _) hK0
  have hg := compressed_grams M X P.unit Y Q.unit hX hY (unit_mul_select P s) (unit_mul_select Q s)
  have hgs : ‖Bᴴ * B - Y‖ ≤ a + K * (2 * e) :=
    hg.1.trans (add_le_add_right hprod a)
  have hgt : ‖B * Bᴴ - X‖ ≤ b + K * (2 * e) :=
    hg.2.trans (add_le_add_right hprod b)
  have hs := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hgs)).mpr hgs
  have ht := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hgt)).mpr hgt
  have h := MatrixRect.gram_bound B Y X hY hX
  rw [abs_sub_comm] at h
  change |X.trace - Y.trace| ≤ 4 * (a ^ 2 + b ^ 2) + 32 * K ^ 2 * e ^ 2
  nlinarith only [h, hs, ht, sq_nonneg (a - K * (2 * e)), sq_nonneg (b - K * (2 * e))]

/-- The ℓ¹ discrepancy between two projected mass distributions is quadratic in the
original row errors and the norm lost on keeping only matching blocks. -/
theorem sum_abs_trace_le_offdiag (P : Partition ι m) (Q : Partition ι n) (M : Matrix m n ℝ)
    {K : ℝ} (hK : opNorm M ≤ K) :
    (∑ i, |(P.proj i).trace - (Q.proj i).trace|) ≤
      8 * (‖Mᴴ * M - Q.unit‖ ^ 2 + ‖M * Mᴴ - P.unit‖ ^ 2) +
        64 * K ^ 2 * ‖M - pinch P Q M‖ ^ 2 := by
  classical
  let d := fun i => (P.proj i).trace - (Q.proj i).trace
  let s := Finset.univ.filter (fun i => 0 ≤ d i)
  let t := Finset.univ.filter (fun i => ¬0 ≤ d i)
  have hpos : (∑ i ∈ s, |d i|) = |(P.select s).trace - (Q.select s).trace| := by
    simp only [Partition.select, trace_sum, ← Finset.sum_sub_distrib]
    change (∑ i ∈ s, |d i|) = |∑ i ∈ s, d i|
    have hp i (hi : i ∈ s) := (Finset.mem_filter.mp hi).2
    rw [abs_of_nonneg (Finset.sum_nonneg hp)]
    exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (hp i hi)
  have hneg : (∑ i ∈ t, |d i|) = |(P.select t).trace - (Q.select t).trace| := by
    simp only [Partition.select, trace_sum, ← Finset.sum_sub_distrib]
    change (∑ i ∈ t, |d i|) = |∑ i ∈ t, d i|
    have hn i (hi : i ∈ t) := (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
    rw [abs_of_nonpos (Finset.sum_nonpos hn), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => abs_of_nonpos (hn i hi)
  change (∑ i, |d i|) ≤ _
  calc
    _ = (∑ i ∈ s, |d i|) + ∑ i ∈ t, |d i| :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ d i) (fun i => |d i|)).symm
    _ ≤ _ := by
      rw [hpos, hneg]
      have hs := select_trace_error P Q M s hK
      have ht := select_trace_error P Q M t hK
      linarith only [hs, ht]

variable {κ : Type*} [Fintype κ]

/-- Bit intertwiners control the total discrepancy of the projected masses,
with no factor counting the labels. -/
theorem sum_abs_trace_le_intertwine (P : Partition ι m) (Q : Partition ι n) (M : Matrix m n ℝ)
    {K : ℝ} (hK : opNorm M ≤ K) (hMl : P.unit * M = M) (hMr : M * Q.unit = M)
    (L : κ → Matrix m m ℝ) (R : κ → Matrix n n ℝ) (b : κ → ι → Bool)
    (hl : ∀ k i, P.proj i * L k = bitScalar (b k i) • P.proj i)
    (hr : ∀ k i, R k * Q.proj i = bitScalar (b k i) • Q.proj i)
    (hsep : ∀ i j, i ≠ j → ∃ k, b k i ≠ b k j) :
    (∑ i, |(P.proj i).trace - (Q.proj i).trace|) ≤
      8 * (‖Mᴴ * M - Q.unit‖ ^ 2 + ‖M * Mᴴ - P.unit‖ ^ 2) +
        64 * K ^ 2 * ∑ k, ‖L k * M - M * R k‖ ^ 2 := by
  refine (sum_abs_trace_le_offdiag P Q M hK).trans ?_
  have he := offdiag_sq_le_intertwine P Q M hMl hMr L R b hl hr hsep
  gcongr

variable {α ξ : Type*} [Fintype α] [Fintype ξ] [DecidableEq ξ]

/-- Equation `body-transport`. The mass of a word is compared with the total
mass of its extensions on two copies of the next level. Norms and traces are
unnormalized and the bit error sum only ranges over prefix positions. -/
theorem sum_abs_extension_trace_le (P : Partition ι m) (Q : Partition ξ n)
    (e : ι × α ≃ ξ) (M : Matrix m (n ⊕ n) ℝ) {K : ℝ} (hK : opNorm M ≤ K)
    (hMl : P.unit * M = M) (hMr : M * fromBlocks Q.unit 0 0 Q.unit = M)
    (L : κ → Matrix m m ℝ) (R : κ → Matrix n n ℝ) (b : κ → ι → Bool)
    (hl : ∀ k i, P.proj i * L k = bitScalar (b k i) • P.proj i)
    (hr : ∀ k i a, R k * Q.proj (e (i, a)) = bitScalar (b k i) • Q.proj (e (i, a)))
    (hsep : ∀ i j, i ≠ j → ∃ k, b k i ≠ b k j) :
    (∑ i, |(P.proj i).trace - 2 * ∑ a, (Q.proj (e (i, a))).trace|) ≤
      8 * (‖Mᴴ * M - fromBlocks Q.unit 0 0 Q.unit‖ ^ 2 + ‖M * Mᴴ - P.unit‖ ^ 2) +
        64 * K ^ 2 * ∑ k, ‖L k * M - M * fromBlocks (R k) 0 0 (R k)‖ ^ 2 := by
  let S := prefixPartition Q e
  let T := doublePartition S
  let R₂ := fun k => fromBlocks (R k) 0 0 (R k)
  have hT : T.unit = fromBlocks Q.unit 0 0 Q.unit := by
    simp only [T, S, double_unit, prefix_unit]
  have hR (k : κ) (i : ι) : R₂ k * T.proj i = bitScalar (b k i) • T.proj i := by
    have hb : R k * S.proj i = bitScalar (b k i) • S.proj i := by
      simp only [S, prefixPartition, Matrix.mul_sum, hr, Finset.smul_sum]
    change fromBlocks (R k) 0 0 (R k) * fromBlocks (S.proj i) 0 0 (S.proj i) =
      bitScalar (b k i) • fromBlocks (S.proj i) 0 0 (S.proj i)
    simp only [fromBlocks_multiply, fromBlocks_smul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, smul_zero, hb]
  have hMr' : M * T.unit = M := by rwa [hT]
  have h := sum_abs_trace_le_intertwine P T M hK hMl hMr' L R₂ b hl hR hsep
  rw [hT] at h
  simpa only [T, S, R₂, double_trace, prefix_trace] using h

#print axioms sum_abs_extension_trace_le

end Networks.MatrixTransport
