import Networks.MatrixCrossBits
import Networks.MatrixRepair

/-! Prefix bit transport after simultaneous bit repair. -/

noncomputable section

namespace Networks.MatrixCross

open Matrix MatrixClock MatrixProgram
open scoped Matrix Matrix.Norms.Frobenius

variable {N d k : ℕ} {Q ι κ : Type}

private theorem coordinate_intertwiner_change {P P' : Mat N}
    (c : GraphCorner.Coordinates P) (c' : GraphCorner.Coordinates P') (V : Mat N) (hV : Contraction V)
    (X Y : Mat c.dim) (X' Y' : Mat c'.dim) :
    ‖Y * compressBetween c c' V - compressBetween c c' V * Y'‖ ≤
      ‖X * compressBetween c c' V - compressBetween c c' V * X'‖ + ‖X - Y‖ + ‖X' - Y'‖ := by
  let W := P * V * P'
  let A := c.extend X
  let B := c.extend Y
  let A' := c'.extend X'
  let B' := c'.extend Y'
  have hW : Contraction W :=
    ((contraction_projection (MatrixCompress.range_projection c)).mul hV).mul
      (contraction_projection (MatrixCompress.range_projection c'))
  rw [norm_between_residual, norm_between_residual, extend_compress_between]
  change ‖B * W - W * B'‖ ≤ ‖A * W - W * A'‖ + ‖X - Y‖ + ‖X' - Y'‖
  have he : B * W - W * B' = (A * W - W * A') + ((B - A) * W - W * (B' - A')) := by noncomm_ring
  rw [he]
  have hl : ‖(B - A) * W‖ ≤ ‖X - Y‖ := by
    refine (mul_right_le hW _).trans ?_
    change ‖c.extend Y - c.extend X‖ ≤ _
    rw [← c.extend_sub, Dove.frobenius_norm_extend, norm_sub_rev]
  have hr : ‖W * (B' - A')‖ ≤ ‖X' - Y'‖ := by
    refine (mul_left_le hW _).trans ?_
    change ‖c'.extend Y' - c'.extend X'‖ ≤ _
    rw [← c'.extend_sub, Dove.frobenius_norm_extend, norm_sub_rev]
  exact ((norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add hl hr)))).trans_eq
    (by rw [add_assoc])

/-- The full prefix bit error after replacing the two local bit families by
commuting projections. Each branch charges both levels' repair errors. -/
def bitTransportBudget (d k n : ℕ) (δ e e' : ℝ) : ℝ :=
  (4 * (n : ℝ) + 4) * pinTransportBudget δ n +
    2 * (MatrixRepair.repairFactor (d * (k * (n + 1))) * e +
      MatrixRepair.repairFactor (d * (k * (n + 2))) * e')

theorem bitTransportBudget_nonneg {n : ℕ} {δ e e' : ℝ} (hδ : 0 ≤ δ) (he : 0 ≤ e) (he' : 0 ≤ e') :
    0 ≤ bitTransportBudget d k n δ e e' := by
  unfold bitTransportBudget pinTransportBudget MatrixGlobal.levelError MatrixRepair.repairFactor
  positivity

variable [Fintype Q] [Fintype ι] [Fintype κ]
variable {p : Fixed Q ι κ} {types : ι → MatrixGlobal.LetterKind} {period n : ℕ}
  {x : MatrixRank.Assignment N d k Q ι κ}
  {L : MatrixGlobal.RoundedClock (MatrixRank.globalAssignment x)
    (MatrixGlobal.error p types period (MatrixRank.globalAssignment x))}

/-- The commuting repaired bits satisfy the same transport relation up to
an additional linear error from the two changes. -/
theorem rounded_bits_intertwine (pins : MatrixRank.Pins d k ι) (hpin : pins.Valid types)
    (hx : (MatrixRank.system pins p types period).Valid x)
    (M : RankLevel p types period x L n) (M' : RankLevel p types period x L (n + 1))
    {E : Mat M.c.dim} {E' : Mat M'.c.dim} {e e' : ℝ}
    (R : MatrixRepair.Rounded (bits pins (n + 1) M.model.X) E e)
    (R' : MatrixRepair.Rounded (bits pins (n + 2) M'.model.X) E' e')
    (i : Fin (d * (k * (n + 1)))) :
    ‖R.bits i * rowAt M M' - rowAt M M' * fromBlocks
      (R'.bits (MatrixWord.prefixIndex d k (n + 1) i)) 0 0 (R'.bits (MatrixWord.prefixIndex d k (n + 1) i))‖ ≤
      bitTransportBudget d k n (MatrixRank.error pins p types period x) e e' := by
  let j := MatrixWord.prefixIndex d k (n + 1) i
  let X := bits pins (n + 1) M.model.X i
  let X' := bits pins (n + 2) M'.model.X j
  let Y := R.bits i
  let Y' := R'.bits j
  let a := (2 * (n : ℝ) + 2) * pinTransportBudget (MatrixRank.error pins p types period x) n
  let b := MatrixRepair.repairFactor (d * (k * (n + 1))) * e
  let b' := MatrixRepair.repairFactor (d * (k * (n + 2))) * e'
  have h (s : Fin 2) : ‖Y * branchAt M M' s - branchAt M M' s * Y'‖ ≤ a + b + b' :=
    (coordinate_intertwiner_change M.c M'.c (roundedBranch p types period x L s)
      (roundedBranch_contraction s) X Y X' Y').trans (add_le_add
        (add_le_add (raw_bits_branch_intertwine pins hpin hx M M' i s) (R.bit_close i)) (R'.bit_close j))
  exact ((row_residual_le Y Y' _ _).trans (add_le_add (h 0) (h 1))).trans_eq (by
    dsimp only [a, b, b', bitTransportBudget]
    ring)

#print axioms raw_bits_intertwine
#print axioms rounded_bits_intertwine
#print axioms rowAt_norm_grams

end Networks.MatrixCross
