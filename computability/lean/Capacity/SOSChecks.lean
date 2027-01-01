import Capacity.SOSCombine
import Capacity.SOSData
import Capacity.SOSIter
import Capacity.SOSRaw

/-! Closed computations for the Netzer–Thom witness.

The permutation puts equal basis products next to each other. A signed
transfer moves the partial sum to the next position. We check the two
products for equality whenever the transfer is nonzero. No uniqueness or
ordering of the resulting groups is needed.
-/
namespace Capacity.SOSChecks

open SOSData SOSRaw SOSSigned SOSIter

def index (rows : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((rows (n / 121) >>> (16 * (n % 121))) % 65536) % 14641

def order (n : ℕ) : ℕ := index orderRows n

def undo (n : ℕ) : ℕ := index inverseRows n

def flow (n : ℕ) : ℤ :=
  Int.ofNat ((flowRows (n / 121) >>> (64 * (n % 121))) % (2^64)) - 2^63

def prod (n : ℕ) : SOSMatrix.R :=
  SOSMatrix.mul (rawInv (order n / 121)) (raw (order n % 121))

def adjacent (n : ℕ) : Bool :=
  flow n == 0 || prod n == prod ((n + 1) % 14641)

def coeff (n : ℕ) : ℤ :=
  SOSCombine.weight col (order n / 121) (order n % 121) +
    flow ((n + 14640) % 14641) - flow n

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem col_small : check (fun i => small (col i)) 121 = true := by decide +kernel

theorem col_good : check (fun i => check (good (col i)) 112) 121 = true := by decide +kernel

/- The 121 rows are split into eleven blocks for separate kernel reductions.
The small block totals are witnesses only. Each is recomputed below. -/
private def blockCheck (p : ℕ → Bool) (n : ℕ) : Bool :=
  check (fun i => check (fun j => p (j + 121 * (i + 11 * n))) 121) 11

private def blockSum (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  total (fun i => total (fun j => f (j + 121 * (i + 11 * n))) 121) 11

private theorem checkBlocks (p : ℕ → Bool) (h : ∀ i : Fin 11, blockCheck p i.val = true) :
    allPairs p = true := by
  simp only [allPairs, check_eq]
  simp only [blockCheck, check_eq] at h
  intro i j
  obtain ⟨⟨a, b⟩, rfl⟩ := (@finProdFinEquiv 11 11).surjective i
  exact h a b j

private theorem sumBlocks (f : ℕ → ℤ) : sumPairs f = total (blockSum f) 11 := by
  simp only [sumPairs, total_eq, blockSum]
  rw [← Equiv.sum_comp (@finProdFinEquiv 11 11)
    (fun i : Fin 121 => ∑ j : Fin 121, f (j.val + 121 * i.val)), Fintype.sum_prod_type]
  rfl

private def valid (n : ℕ) : Bool :=
  blockCheck (fun k => undo (order k) == k) n &&
  blockCheck (fun k => order (undo k) == k) n &&
  blockCheck adjacent n &&
  blockSum coeff n == (expected n).1 &&
  blockSum (fun k => |coeff k|) n == (expected n).2

private theorem block0 : valid 0 = true := by decide +kernel
private theorem block1 : valid 1 = true := by decide +kernel
private theorem block2 : valid 2 = true := by decide +kernel
private theorem block3 : valid 3 = true := by decide +kernel
private theorem block4 : valid 4 = true := by decide +kernel
private theorem block5 : valid 5 = true := by decide +kernel
private theorem block6 : valid 6 = true := by decide +kernel
private theorem block7 : valid 7 = true := by decide +kernel
private theorem block8 : valid 8 = true := by decide +kernel
private theorem block9 : valid 9 = true := by decide +kernel
private theorem block10 : valid 10 = true := by decide +kernel

private theorem valid_all (n : Fin 11) : valid n.val = true := by
  fin_cases n
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10

private theorem valid_spec (n : Fin 11) :
    blockCheck (fun k => undo (order k) == k) n.val = true ∧
    blockCheck (fun k => order (undo k) == k) n.val = true ∧
    blockCheck adjacent n.val = true ∧
    blockSum coeff n.val = (expected n.val).1 ∧
    blockSum (fun k => |coeff k|) n.val = (expected n.val).2 := by
  simpa only [valid, Bool.and_eq_true, beq_iff_eq, and_assoc] using valid_all n

theorem left_inv : allPairs (fun n => undo (order n) == n) = true :=
  checkBlocks _ (fun n => (valid_spec n).1)

theorem right_inv : allPairs (fun n => order (undo n) == n) = true :=
  checkBlocks _ (fun n => (valid_spec n).2.1)

theorem transfers : allPairs adjacent = true :=
  checkBlocks _ (fun n => (valid_spec n).2.2.1)

private theorem sum_eq (f g : ℕ → ℤ) (h : ∀ i : Fin 11, blockSum f i.val = g i.val) :
    sumPairs f = total g 11 := by
  rw [sumBlocks, total_eq, total_eq]
  exact Finset.sum_congr rfl fun i _ => h i

theorem aug : sumPairs coeff = 0 := by
  refine (sum_eq coeff (fun i => (expected i).1) (fun i => (valid_spec i).2.2.2.1)).trans ?_
  decide +kernel

theorem mass : sumPairs (fun n => |coeff n|) = 328114781270964 := by
  refine (sum_eq _ (fun i => (expected i).2) (fun i => (valid_spec i).2.2.2.2)).trans ?_
  decide +kernel

end Capacity.SOSChecks
