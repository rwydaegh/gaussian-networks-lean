import Networks.MatrixCrossPins

/-! Prefix bit transport before simultaneous bit repair. -/

noncomputable section

namespace Networks.MatrixCross

open Matrix MatrixClock MatrixProgram
open scoped Matrix Matrix.Norms.Frobenius

variable {N d k : ℕ} {Q ι κ : Type}

/-- Read the bit formula in chronological printer order. -/
def bits (pins : MatrixRank.Pins d k ι) (n : ℕ) (A : ι → Mat N)
    (i : Fin (d * (k * n))) : Mat N :=
  let (l, r, j) := (MatrixWord.indexEquiv d k n).symm i
  MatrixReadBits.bit 1 (MatrixPrinted.sign (A (pins.B j r)))
    (MatrixPrinted.sign (A (pins.C j r))) (A pins.U) l.val

@[simp] theorem bits_index (pins : MatrixRank.Pins d k ι) (n : ℕ) (A : ι → Mat N)
    (l : Fin n) (r : Fin k) (j : Fin d) : bits pins n A (MatrixWord.index l r j) =
      MatrixReadBits.bit 1 (MatrixPrinted.sign (A (pins.B j r)))
        (MatrixPrinted.sign (A (pins.C j r))) (A pins.U) l.val := by
  simp [bits, MatrixWord.index]

theorem bits_printed (n : ℕ) (A : MatrixPrinted.Symbol d k → Mat N) :
    bits (MatrixPrinted.Symbol.pins d k) n A = MatrixPrinted.bits n A := rfl

private theorem extend_pow_mul {P : Mat N} (c : GraphCorner.Coordinates P)
    (U X : Mat c.dim) (l : ℕ) : c.extend (U ^ l * X) = (c.extend U) ^ l * c.extend X := by
  induction l with
  | zero => simp only [pow_zero, Matrix.one_mul]
  | succ l ih =>
    rw [pow_succ' U, Matrix.mul_assoc, c.extend_mul, ih, pow_succ', Matrix.mul_assoc]

private theorem extend_mul_pow {P : Mat N} (c : GraphCorner.Coordinates P)
    (U X : Mat c.dim) (l : ℕ) : c.extend (X * U ^ l) = c.extend X * (c.extend U) ^ l := by
  induction l with
  | zero => simp only [pow_zero, Matrix.mul_one]
  | succ l ih =>
    rw [pow_succ U, ← Matrix.mul_assoc, c.extend_mul, ih, pow_succ, Matrix.mul_assoc]

private theorem extend_bit {P : Mat N} (c : GraphCorner.Coordinates P)
    (B C U : Mat c.dim) (l : ℕ) : c.extend (MatrixReadBits.bit 1 B C U l) =
      MatrixReadBits.bit P (c.extend B) (c.extend C) (c.extend U) l := by
  have hs : c.extend (MatrixReadBits.shiftedSign B U l) =
      MatrixReadBits.shiftedSign (c.extend B) (c.extend U) l := by
    unfold MatrixReadBits.shiftedSign
    rw [extend_mul_pow, extend_pow_mul, c.extend_transpose]
  have hsmul (a : ℝ) (X : Mat c.dim) : c.extend (a • X) = a • c.extend X := by
    simp only [GraphCorner.Coordinates.extend, Matrix.mul_smul, Matrix.smul_mul]
  unfold MatrixReadBits.bit
  simp only [hsmul, c.extend_sub, c.extend_one, pow_two, c.extend_mul, hs]

/-- The bit formula intertwines between two actual coordinate spaces. This
uses the square ambient estimate only through the isometric extensions. -/
theorem coordinate_bit_intertwine {P P' : Mat N}
    (c : GraphCorner.Coordinates P) (c' : GraphCorner.Coordinates P') (V : Mat N)
    {B C U : Mat c.dim} {B' C' U' : Mat c'.dim} {e : ℝ}
    (hB : Contraction B) (hB' : Contraction B') (hC : Contraction C) (hC' : Contraction C')
    (hU : Contraction U) (hU' : Contraction U')
    (hBM : ‖B * compressBetween c c' V - compressBetween c c' V * B'‖ ≤ e)
    (hCM : ‖C * compressBetween c c' V - compressBetween c c' V * C'‖ ≤ e)
    (hUM : ‖U * compressBetween c c' V - compressBetween c c' V * U'‖ ≤ e)
    (hUtM : ‖Uᵀ * compressBetween c c' V - compressBetween c c' V * U'ᵀ‖ ≤ e)
    (l : ℕ) :
    ‖MatrixReadBits.bit 1 B C U l * compressBetween c c' V -
      compressBetween c c' V * MatrixReadBits.bit 1 B' C' U' l‖ ≤ (2 * (l : ℝ) + 2) * e := by
  let M := compressBetween c c' V
  let W := P * V * P'
  have hP := MatrixCompress.range_projection c
  have hP' := MatrixCompress.range_projection c'
  have hcorner : P * W = W * P' := by
    dsimp only [W]
    rw [← Matrix.mul_assoc P (P * V) P', ← Matrix.mul_assoc P P V, hP.2,
      Matrix.mul_assoc (P * V) P' P', hP'.2]
  have lift {A : Mat c.dim} {A' : Mat c'.dim} (h : ‖A * M - M * A'‖ ≤ e) :
      ‖c.extend A * W - W * c'.extend A'‖ ≤ e := by
    rw [norm_between_residual, extend_compress_between] at h
    exact h
  have hUt : ‖(c.extend U)ᵀ * W - W * (c'.extend U')ᵀ‖ ≤ e := by
    rw [← c.extend_transpose, ← c'.extend_transpose]
    exact lift hUtM
  rw [norm_between_residual, extend_bit, extend_bit, extend_compress_between]
  exact MatrixReadBits.bit_intertwine hcorner
    (MatrixCompress.contraction_extend c _ hB) (MatrixCompress.contraction_extend c' _ hB')
    (MatrixCompress.contraction_extend c _ hC) (MatrixCompress.contraction_extend c' _ hC')
    (MatrixCompress.contraction_extend c _ hU) (MatrixCompress.contraction_extend c' _ hU')
    (lift hBM) (lift hCM) (lift hUM) hUt l

variable [Fintype Q] [Fintype ι] [Fintype κ]
variable {p : Fixed Q ι κ} {types : ι → MatrixGlobal.LetterKind} {period n : ℕ}
  {x : MatrixRank.Assignment N d k Q ι κ}
  {L : MatrixGlobal.RoundedClock (MatrixRank.globalAssignment x)
    (MatrixGlobal.error p types period (MatrixRank.globalAssignment x))}

theorem raw_bits_branch_intertwine (pins : MatrixRank.Pins d k ι) (hpin : pins.Valid types)
    (hx : (MatrixRank.system pins p types period).Valid x)
    (M : RankLevel p types period x L n) (M' : RankLevel p types period x L (n + 1))
    (i : Fin (d * (k * (n + 1)))) (s : Fin 2) :
    ‖bits pins (n + 1) M.model.X i * branchAt M M' s -
      branchAt M M' s * bits pins (n + 2) M'.model.X (MatrixWord.prefixIndex d k (n + 1) i)‖ ≤
      (2 * (n : ℝ) + 2) * pinTransportBudget (MatrixRank.error pins p types period x) n := by
  obtain ⟨l, r, j, rfl⟩ := MatrixWord.index_surjective i
  rw [bits_index, MatrixWord.prefixIndex_index, bits_index]
  let ε := pinTransportBudget (MatrixRank.error pins p types period x) n
  have he : 0 ≤ ε := by dsimp [ε, pinTransportBudget, MatrixGlobal.levelError, MatrixRank.error]; positivity
  have hℓ : (l.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l.isLt
  have hB := pin_intertwine pins hpin hx M M' (.B j r) false s
  have hC := pin_intertwine pins hpin hx M M' (.C j r) false s
  have hU := pin_intertwine pins hpin hx M M' .U false s
  have hUt := pin_intertwine pins hpin hx M M' .U true s
  have h := coordinate_bit_intertwine M.c M'.c (roundedBranch p types period x L s)
    (local_pin_contraction pins hpin M (.B j r) false) (local_pin_contraction pins hpin M' (.B j r) false)
    (local_pin_contraction pins hpin M (.C j r) false) (local_pin_contraction pins hpin M' (.C j r) false)
    (local_pin_contraction pins hpin M .U false) (local_pin_contraction pins hpin M' .U false)
    hB hC hU hUt l.val
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) he)

/-- The prefix bits read by the two controllers approximately intertwine
 the genuine rectangular map between the adjacent levels. -/
theorem raw_bits_intertwine (pins : MatrixRank.Pins d k ι) (hpin : pins.Valid types)
    (hx : (MatrixRank.system pins p types period).Valid x)
    (M : RankLevel p types period x L n) (M' : RankLevel p types period x L (n + 1))
    (i : Fin (d * (k * (n + 1)))) :
    let X := bits pins (n + 1) M.model.X i
    let X' := bits pins (n + 2) M'.model.X (MatrixWord.prefixIndex d k (n + 1) i)
    let Y := rowAt M M'
    ‖X * Y - Y * fromBlocks X' 0 0 X'‖ ≤
      (4 * (n : ℝ) + 4) * pinTransportBudget (MatrixRank.error pins p types period x) n := by
  refine (row_residual_le _ _ _ _).trans ?_
  exact (add_le_add (raw_bits_branch_intertwine pins hpin hx M M' i 0)
    (raw_bits_branch_intertwine pins hpin hx M M' i 1)).trans_eq (by ring)

end Networks.MatrixCross
