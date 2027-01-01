import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred

/-! Boolean and integer folds for checking a finite certificate. -/
namespace Capacity.SOSIter

open scoped BigOperators

/-- Check the first `n` entries of a Boolean predicate. -/
def check (p : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true (fun k a => a && p k)

/-- Sum the first `n` entries of an integer-valued function. -/
def total (f : ℕ → ℤ) : ℕ → ℤ :=
  Nat.rec 0 (fun k a => a + f k)

theorem check_eq (p : ℕ → Bool) (n : ℕ) :
    check p n = true ↔ ∀ i : Fin n, p i.val = true := by
  induction n with
  | zero => simp [check]
  | succ n ih =>
    change (check p n && p n) = true ↔ ∀ i : Fin (n + 1), p i.val = true
    rw [Bool.and_eq_true, ih, Fin.forall_fin_succ']
    rfl

theorem total_eq (f : ℕ → ℤ) (n : ℕ) :
    total f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total f n + f n = _
    rw [ih, Fin.sum_univ_castSucc]
    rfl

/-- Check the entries in 121 consecutive blocks of length 121. -/
def allPairs (p : ℕ → Bool) : Bool :=
  check (fun i => check (fun j => p (j + 121 * i)) 121) 121

/-- Sum the entries in 121 consecutive blocks of length 121. -/
def sumPairs (f : ℕ → ℤ) : ℤ :=
  total (fun i => total (fun j => f (j + 121 * i)) 121) 121

theorem allPairs_eq (p : ℕ → Bool) :
    allPairs p = true ↔ ∀ i : Fin 14641, p i.val = true := by
  simp only [allPairs, check_eq]
  let e : Fin 121 × Fin 121 ≃ Fin 14641 := finProdFinEquiv
  constructor
  · intro h k
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
    exact h i j
  · intro h i j
    exact h (e (i, j))

theorem sumPairs_eq (f : ℕ → ℤ) :
    sumPairs f = ∑ i : Fin 14641, f i.val := by
  let e : Fin 121 × Fin 121 ≃ Fin 14641 := finProdFinEquiv
  rw [← Equiv.sum_comp e (fun i => f i.val), Fintype.sum_prod_type]
  simp only [sumPairs, total_eq]
  rfl

end Capacity.SOSIter
