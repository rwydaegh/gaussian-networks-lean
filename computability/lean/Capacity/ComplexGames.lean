import Capacity.PortAssign
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Realifying the projective measurements of a finite game. -/

namespace Capacity

open Matrix BigOperators
open scoped Matrix ComplexConjugate

namespace ComplexGames

variable {n : Type*}

/-- The real matrix of a complex matrix acting on real and imaginary parts. -/
noncomputable def blocks (M : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

@[simp] theorem blocks_zero : blocks (0 : Matrix n n ℂ) = 0 := by
  ext i j
  cases i <;> cases j <;> simp [blocks]

@[simp] theorem blocks_add (M N : Matrix n n ℂ) : blocks (M + N) = blocks M + blocks N := by
  ext i j
  cases i <;> cases j <;> simp [blocks, Complex.add_re, Complex.add_im, add_comm]

@[simp] theorem blocks_one [DecidableEq n] : blocks (1 : Matrix n n ℂ) = 1 := by
  have hre : (1 : Matrix n n ℂ).map Complex.re = (1 : Matrix n n ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have him : (1 : Matrix n n ℂ).map Complex.im = (0 : Matrix n n ℝ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply, apply_ite, Complex.one_im, Complex.zero_im,
      ite_self, Matrix.zero_apply]
  rw [blocks, hre, him, neg_zero, fromBlocks_one]

@[simp] theorem blocks_mul [Fintype n] (M N : Matrix n n ℂ) :
    blocks (M * N) = blocks M * blocks N := by
  ext i j
  cases i <;> cases j <;>
    simp [blocks, Matrix.mul_apply, Fintype.sum_sum_type, Complex.mul_re, Complex.mul_im,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, Complex.re_sum,
      Complex.im_sum] <;> ring

@[simp] theorem blocks_conjTranspose (M : Matrix n n ℂ) :
    blocks Mᴴ = (blocks M)ᵀ := by
  ext i j
  cases i <;> cases j <;>
    simp [blocks, conjTranspose_apply, transpose_apply]

theorem trace_blocks [Fintype n] (M : Matrix n n ℂ) :
    (blocks M).trace = 2 * M.trace.re := by
  simp [blocks, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Complex.re_sum]
  ring

/-- The block map preserves identities, sums, and products. -/
noncomputable def blocksHom [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →+* Matrix (n ⊕ n) (n ⊕ n) ℝ where
  toFun := blocks
  map_zero' := blocks_zero
  map_one' := blocks_one
  map_add' := blocks_add
  map_mul' := blocks_mul

/-- Realification on the standard coordinate type of twice the dimension. -/
noncomputable def realify (k : ℕ) : Matrix (Fin k) (Fin k) ℂ →+* Matrix (Fin (k + k)) (Fin (k + k)) ℝ :=
  (Matrix.reindexRingEquiv ℝ finSumFinEquiv).toRingHom.comp blocksHom

variable {k : ℕ}

theorem realify_conjTranspose (M : Matrix (Fin k) (Fin k) ℂ) :
    realify k Mᴴ = (realify k M)ᵀ := by
  change Matrix.reindex finSumFinEquiv finSumFinEquiv (blocks Mᴴ) =
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (blocks M))ᵀ
  rw [blocks_conjTranspose, transpose_reindex]

theorem trace_realify (M : Matrix (Fin k) (Fin k) ℂ) :
    (realify k M).trace = 2 * M.trace.re := by
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv (blocks M)).trace = _
  rw [← trace_blocks]
  exact Equiv.sum_comp finSumFinEquiv.symm (fun i => blocks M i i)

/-- Each realified product has twice the real part of the unnormalized complex trace. -/
theorem trace_realify_mul (M N : Matrix (Fin k) (Fin k) ℂ) :
    (realify k M * realify k N).trace = 2 * (M * N).trace.re := by
  rw [← map_mul, trace_realify]

/-- The normalized trace agrees with the real part of the normalized complex trace. -/
theorem tau_realify_mul (M N : Matrix (Fin k) (Fin k) ℂ) :
    Edge.tau (realify k M * realify k N) = (M * N).trace.re / (k : ℝ) := by
  rw [Edge.tau, trace_realify_mul, Fintype.card_fin, Nat.cast_add, ← two_mul (k : ℝ)]
  exact mul_div_mul_left _ _ (by norm_num)

end ComplexGames

namespace FiniteGame

variable {A : ℕ} (F : FiniteGame A)

open ComplexGames

/-- Total trace of losing pairs for a complex matrix family. -/
noncomputable def complexTestTotal {k : ℕ}
    (E : Fin F.questions → Fin A → Matrix (Fin k) (Fin k) ℂ) : ℂ :=
  ∑ t, ∑ ab ∈ F.losing t, (E (F.question (t, false)) ab.1 * E (F.question (t, true)) ab.2).trace

/-- Perfect projective measurements in a positive complex dimension. -/
def ComplexPerfect : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (E : Fin F.questions → Fin A → Matrix (Fin k) (Fin k) ℂ),
    (∀ x a, (E x a).IsHermitian ∧ E x a * E x a = E x a) ∧
    (∀ x, (∑ a, E x a) = 1) ∧ F.complexTestTotal E = 0

/-- On every finite test list, realification doubles the unnormalized real losing total. -/
theorem testTotal_realify {k : ℕ}
    (E : Fin F.questions → Fin A → Matrix (Fin k) (Fin k) ℂ) :
    F.testTotal (fun x a => realify k (E x a)) = 2 * (F.complexTestTotal E).re := by
  simp only [testTotal, complexTestTotal, trace_realify_mul, Complex.re_sum, Finset.mul_sum]

/-- A perfect complex strategy gives a perfect real strategy in twice the dimension. -/
theorem ComplexPerfect.toPerfect {F : FiniteGame A} (h : F.ComplexPerfect) : F.Perfect := by
  obtain ⟨k, hk, E, hE, hsum, hloss⟩ := h
  refine ⟨k + k, Nat.add_pos_left hk k, fun x a => realify k (E x a), ?_, ?_, ?_⟩
  · intro x a
    refine ⟨?_, ?_⟩
    · rw [← realify_conjTranspose, (hE x a).1.eq]
    · rw [← map_mul, (hE x a).2]
  · intro x
    rw [← map_sum, hsum, map_one]
  · rw [F.testTotal_realify, hloss, Complex.zero_re, mul_zero]

end FiniteGame
end Capacity
