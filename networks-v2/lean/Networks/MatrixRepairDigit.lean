import Networks.MatrixRepair
import Networks.MatrixWord

/-! Digit marginals of the repaired bit partition. -/

noncomputable section

namespace Networks.MatrixRepair.Rounded

open Matrix MatrixBlocks MatrixClock MatrixTruncate MatrixWord MatrixLowerClock
open scoped BigOperators Matrix Matrix.Norms.Frobenius
variable {N d k n : ℕ} {X : Fin (d * (k * (n + 1))) → Mat N} {E : Mat N} {e : ℝ}

/-- The repaired joint partition indexed by base-`2^k` digit words. -/
def wordPartition (r : Rounded X E e) : Partition (Word d k (n + 1)) (Fin N) where
  proj w := r.partition.proj (encode w)
  isProjection w := r.partition.isProjection (encode w)
  orthogonal _w _v hwv := r.partition.orthogonal _ _ (fun h => hwv ((equiv d k (n + 1)).injective h))

@[simp] theorem wordPartition_unit (r : Rounded X E e) : r.wordPartition.unit = 1 := by
  change (∑ w : Word d k (n + 1), r.partition.proj (encode w)) = 1
  refine (Equiv.sum_comp (equiv d k (n + 1)) r.partition.proj).trans ?_
  exact r.partition_unit

theorem wordPartition_bit (r : Rounded X E e) (i : Fin (d * (k * (n + 1))))
    (w : Word d k (n + 1)) :
    r.bits i * r.wordPartition.proj w = bitScalar (encode w i) • r.wordPartition.proj w :=
  r.bit_partition i (encode w)

theorem wordPartition_claim (r : Rounded X E e) (w : Word d k (n + 1)) :
    Commute r.claim (r.wordPartition.proj w) := r.claim_partition (encode w)

private theorem word_bit_marginal (r : Rounded X E e) (i : Fin (d * (k * (n + 1)))) :
    (∑ w : Word d k (n + 1), bitScalar (encode w i) * (r.wordPartition.proj w).trace) =
      (r.bits i).trace := by
  refine (Equiv.sum_comp (equiv d k (n + 1))
    (fun u => bitScalar (u i) * (r.partition.proj u).trace)).trans ?_
  exact (r.bit_marginal i).symm

/-- The expected last digit in the word partition is the MSB-first weighted
sum of the last-digit bit traces. -/
theorem last_digit_marginal (r : Rounded X E e) (j : Fin d) :
    (∑ w : Word d k (n + 1), (last w j : ℝ) * (r.wordPartition.proj w).trace) =
      ∑ i : Fin k, (2 : ℝ) ^ (k - 1 - i.val) * (r.bits (index (Fin.last n) i j)).trace := by
  calc
    _ = ∑ w : Word d k (n + 1), ∑ i : Fin k, (2 : ℝ) ^ (k - 1 - i.val) *
        (bitScalar (encode w (index (Fin.last n) i j)) * (r.wordPartition.proj w).trace) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [digit_eq_real_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, encode_index]
      change _ * ((bitValue (digitBits (last w j) i) : ℝ) * _) =
        _ * (bitScalar (digitBits (last w j) i) * _)
      cases digitBits (last w j) i <;> simp [bitValue, bitScalar]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, r.word_bit_marginal]

/-- Comparison with the printed digit target, with an explicit coefficient
and no dependence on the dimension or the number of joint words. -/
theorem last_digit_trace_error (r : Rounded X E e) (j : Fin d) (T : Fin k → Mat N)
    (hT : ∀ i, Capacity.Edge.IsProjection (T i))
    (hr : ∀ i, ‖T i - X (index (Fin.last n) i j)‖ ≤ e) :
    |(∑ i : Fin k, (2 : ℝ) ^ (k - 1 - i.val) * (T i).trace) -
        ∑ w : Word d k (n + 1), (last w j : ℝ) * (r.wordPartition.proj w).trace| ≤
      (∑ i : Fin k, (2 : ℝ) ^ (k - 1 - i.val)) *
        ((1 + repairFactor (d * (k * (n + 1)))) * e) ^ 2 := by
  rw [last_digit_marginal]
  exact r.weighted_trace_error (fun i => index (Fin.last n) i j)
    (fun i => (2 : ℝ) ^ (k - 1 - i.val)) (fun _ => by positivity) T hT hr

end Networks.MatrixRepair.Rounded

#print axioms Networks.MatrixRepair.Rounded.last_digit_marginal
#print axioms Networks.MatrixRepair.Rounded.last_digit_trace_error
