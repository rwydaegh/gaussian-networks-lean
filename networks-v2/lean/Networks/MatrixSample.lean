import Networks.MatrixRepairDigit
import Networks.MatrixRankLevels
import Networks.MatrixPrinted
import Networks.MatrixTruncate

/-! Digit and root estimates for one common system of level coordinates.
All masses divide by the ambient matrix size, including zero level spaces. -/
noncomputable section
namespace Networks.MatrixSample

open Matrix Capacity.Edge Networks.MatrixClock Networks.MatrixPrinted
open Networks.MatrixTruncate Networks.MatrixRepair
open scoped Matrix Matrix.Norms.Frobenius
variable {N d k m n : ℕ} {a : ℝ}

theorem projection_bounds {P : Mat N} (h : IsProjection P) :
    0 ≤ P.trace ∧ P.trace ≤ N := by
  have hp := Gram.frobenius_sq_eq_trace P
  rw [conjTranspose_eq_transpose_of_trivial, h.1, h.2] at hp
  have hc := Gram.frobenius_sq_eq_trace (1-P)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, h.1,
    sub_mul, one_mul, mul_sub, mul_one, h.2, sub_self, sub_zero, trace_sub,
    trace_one, Fintype.card_fin] at hc
  exact ⟨by linarith [sq_nonneg ‖P‖], by linarith [sq_nonneg ‖1-P‖]⟩

abbrev Repair (A : Symbol d k → Mat m) (n : ℕ) (a : ℝ) :=
  Rounded (bits (n+1) A) (A .E) a

variable {A : Symbol d k → Mat m}

theorem repair_exists {s : MatrixSeed.ListOfRows (d * (k * (n+1)))}
    (ht : LevelTests s A a) : Nonempty (Repair A n a) :=
  exists_rounded_bits_claim _ _ ht.tests.contract ht.tests.claim ht.tests.nonneg
    ht.tests.symm ht.tests.idem ht.tests.comm
    (fun i => (norm_sub_rev _ _).le.trans (ht.tests.commE i))

def mass (r : Repair A n a) (N : ℕ) (w : Word d k (n+1)) :=
  (r.wordPartition.proj w).trace / N

theorem mass_nonneg (r : Repair A n a) (N : ℕ) (w : Word d k (n+1)) :
    0 ≤ mass r N w :=
  div_nonneg (projection_bounds (r.wordPartition.isProjection w)).1 (Nat.cast_nonneg _)

theorem mass_sum (r : Repair A n a) (N : ℕ) :
    ∑ w, mass r N w = (m : ℝ) / N := by
  unfold mass
  rw [← Finset.sum_div, ← Matrix.trace_sum]
  change r.wordPartition.unit.trace / N = _
  rw [Rounded.wordPartition_unit, trace_one, Fintype.card_fin]

theorem mass_sum_extended {P : Mat N} (c : GraphCorner.Coordinates P)
    {A : Symbol d k → Mat c.dim} (r : Repair A n a) :
    ∑ w, mass r N w = P.trace / N := by
  rw [mass_sum, c.trace_range]

theorem root_error {x y δ : ℝ} (N : ℕ)
    (h : |x - 2*y| ≤ 64 * MatrixRank.localityBudget δ 0 ^ 2) :
    |x / N - 2 * (y / N)| ≤ 262144 * (δ ^ 2 / N) := by
  rw [← mul_div_assoc, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold MatrixRank.localityBudget at h
  norm_num at h
  linarith

theorem mass_root_error {x δ : ℝ} (hN : 0 < N) (h : |2*x - N| ≤ 4 * (6 * δ)^2) :
    |2 * (x / N) - 1| ≤ 262144 * (δ ^ 2 / N) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have he : 2 * (x / N) - 1 = (2*x-N)/N := by field_simp
  rw [he, abs_div, Nat.abs_cast, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg δ]) (Nat.cast_nonneg _)

def digitFactor (d k n : ℕ) : ℝ :=
  (∑ i : Fin k, (2 : ℝ) ^ (k-1-i.val)) * (1 + repairFactor (d*(k*(n+1)))) ^ 2

def rankFactor (k : ℕ) : ℝ := 4 * (2 : ℝ)^k * (12 * 128 : ℝ)^2

theorem digit_error {s : MatrixSeed.ListOfRows (d*(k*(n+1)))}
    (ht : LevelTests s A a) (r : Repair A n a) (N : ℕ) (j : Fin d) (x y δ : ℝ)
    (hr : |(2 : ℝ)^k * x - (∑ i : Fin k, (2 : ℝ)^(k-1-i.val) *
      (A (.T j i)).trace) - 2*y| ≤ 4 * (2 : ℝ)^k *
      (12 * MatrixRank.localityBudget δ (n+1)) ^ 2) :
    |base k * (x/N) - (∑ w, (last w j : ℝ) * mass r N w) - 2*(y/N)| ≤
      (rankFactor k * (2 : ℝ)^(2*n) * δ^2 + digitFactor d k n * a^2) / N := by
  have hd := r.last_digit_trace_error j (fun i => A (.T j i)) (ht.digit_proj j) (ht.digit j)
  simp only [mass, ← mul_div_assoc, ← Finset.sum_div, ← sub_div,
    abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : 4 * (2 : ℝ)^k * (12 * MatrixRank.localityBudget δ (n+1)) ^ 2 =
      rankFactor k * (2 : ℝ)^(2*n) * δ^2 := by
    unfold rankFactor MatrixRank.localityBudget
    rw [Nat.mul_comm 2 n, pow_mul, pow_succ, pow_succ]
    ring
  rw [he] at hr
  unfold digitFactor base
  rw [mul_pow (1 + repairFactor (d*(k*(n+1))))] at hd
  rw [abs_le] at hr hd ⊢
  constructor <;> linarith only [hr.1, hr.2, hd.1, hd.2]

end Networks.MatrixSample
#print axioms Networks.MatrixSample.digit_error
