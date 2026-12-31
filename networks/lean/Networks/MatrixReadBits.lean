import Networks.MatrixClock

/-! Read a clock bit from two signs and the shift, and bound its intertwining defect. -/

namespace Networks.MatrixReadBits

open Matrix MatrixClock
open scoped Matrix

noncomputable section

variable {N : ℕ}

/-- Conjugate the stored sign using the shift. The transpose is its inverse
when the shift is orthogonal on the corner. -/
def shiftedSign (B U : Mat N) (l : ℕ) : Mat N := U ^ l * B * Uᵀ ^ l

/-- The bit formula with `P` as the identity of the active corner. -/
def bit (P B C U : Mat N) (l : ℕ) : Mat N :=
  (1 / 2 : ℝ) • (P - (C * shiftedSign B U l) ^ 2)

theorem shiftedSign_contraction {B U : Mat N} (hB : Contraction B) (hU : Contraction U)
    (l : ℕ) : Contraction (shiftedSign B U l) :=
  ((hU.pow l).mul hB).mul (hU.transpose.pow l)

section OperatorNorm
open scoped Matrix.Norms.L2Operator

theorem bit_contraction {P B C U : Mat N} (hP : Contraction P)
    (hB : Contraction B) (hC : Contraction C) (hU : Contraction U) (l : ℕ) :
    Contraction (bit P B C U l) := by
  have hw : opNorm ((C * shiftedSign B U l) ^ 2) ≤ 1 :=
    (hC.mul (shiftedSign_contraction hB hU l)).pow 2
  have hP' : opNorm P ≤ 1 := hP
  change ‖(1 / 2 : ℝ) • (P - (C * shiftedSign B U l) ^ 2)‖ ≤ 1
  have h : ‖P - (C * shiftedSign B U l) ^ 2‖ ≤ 2 := by
    change opNorm (P - (C * shiftedSign B U l) ^ 2) ≤ 2
    exact (opNorm_sub _ _).trans (by linarith)
  exact (norm_smul_le _ _).trans (by norm_num [Real.norm_eq_abs]; linarith)

end OperatorNorm

open scoped Matrix.Norms.Frobenius

/-- The Frobenius errors of two intertwining rows add under composition. -/
theorem mul_intertwine {M A A' B B' : Mat N} {a b : ℝ}
    (hA : Contraction A) (hB' : Contraction B')
    (ha : ‖A * M - M * A'‖ ≤ a) (hb : ‖B * M - M * B'‖ ≤ b) :
    ‖(A * B) * M - M * (A' * B')‖ ≤ a + b := by
  have hsplit : (A * B) * M - M * (A' * B') =
      A * (B * M - M * B') + (A * M - M * A') * B' := by noncomm_ring
  rw [hsplit]
  calc
    _ ≤ b + a := (norm_add_le _ _).trans
      (add_le_add ((mul_left_le hA _).trans hb) ((mul_right_le hB' _).trans ha))
    _ = _ := add_comm b a

/-- A power accumulates at most one copy of the letter's error per factor. -/
theorem pow_intertwine {M A A' : Mat N} {e : ℝ}
    (hA : Contraction A) (hA' : Contraction A')
    (he : ‖A * M - M * A'‖ ≤ e) (l : ℕ) :
    ‖A ^ l * M - M * A' ^ l‖ ≤ (l : ℝ) * e := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ A, pow_succ A', Nat.cast_succ, add_mul, one_mul]
    exact mul_intertwine (hA.pow l) hA' ih he

/-- For the conjugated sign, the two strings of shift factors contribute
`l` errors each and the stored sign contributes one. -/
theorem shiftedSign_intertwine {M B B' U U' : Mat N} {e : ℝ}
    (hB : Contraction B) (hB' : Contraction B')
    (hU : Contraction U) (hU' : Contraction U')
    (hBM : ‖B * M - M * B'‖ ≤ e) (hUM : ‖U * M - M * U'‖ ≤ e)
    (htM : ‖Uᵀ * M - M * U'ᵀ‖ ≤ e) (l : ℕ) :
    ‖shiftedSign B U l * M - M * shiftedSign B' U' l‖ ≤ (2 * (l : ℝ) + 1) * e := by
  have h₁ := mul_intertwine (hU.pow l) hB' (pow_intertwine hU hU' hUM l) hBM
  have h₂ := mul_intertwine ((hU.pow l).mul hB) (hU'.transpose.pow l) h₁
    (pow_intertwine hU.transpose hU'.transpose htM l)
  unfold shiftedSign
  exact h₂.trans_eq (by ring)

/-- Translating the product that defines the bit uses four strings of `l` shift factors and
four signs. The factor `1/2` gives the displayed error of `(2*l+2)*e`. -/
theorem bit_intertwine {M P P' B B' C C' U U' : Mat N} {e : ℝ}
    (hP : P * M = M * P') (hB : Contraction B) (hB' : Contraction B')
    (hC : Contraction C) (hC' : Contraction C') (hU : Contraction U) (hU' : Contraction U')
    (hBM : ‖B * M - M * B'‖ ≤ e) (hCM : ‖C * M - M * C'‖ ≤ e)
    (hUM : ‖U * M - M * U'‖ ≤ e) (htM : ‖Uᵀ * M - M * U'ᵀ‖ ≤ e) (l : ℕ) :
    ‖bit P B C U l * M - M * bit P' B' C' U' l‖ ≤ (2 * (l : ℝ) + 2) * e := by
  let X := C * shiftedSign B U l
  let X' := C' * shiftedSign B' U' l
  have hx : Contraction X := hC.mul (shiftedSign_contraction hB hU l)
  have hx' : Contraction X' := hC'.mul (shiftedSign_contraction hB' hU' l)
  have hxM : ‖X * M - M * X'‖ ≤ (2 * (l : ℝ) + 2) * e :=
    (mul_intertwine hC (shiftedSign_contraction hB' hU' l) hCM
      (shiftedSign_intertwine hB hB' hU hU' hBM hUM htM l)).trans_eq (by ring)
  have hpow := pow_intertwine hx hx' hxM 2
  have hsplit : bit P B C U l * M - M * bit P' B' C' U' l =
      -(1 / 2 : ℝ) • (X ^ 2 * M - M * X' ^ 2) := by
    change ((1 / 2 : ℝ) • (P - X ^ 2)) * M - M * ((1 / 2 : ℝ) • (P' - X' ^ 2)) = _
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, mul_sub, hP, neg_smul, ← smul_neg]
    congr 1
    abel
  rw [hsplit, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_eq (by push_cast; ring)

end
end Networks.MatrixReadBits

#print axioms Networks.MatrixReadBits.bit_intertwine
#print axioms Networks.MatrixReadBits.bit_contraction
