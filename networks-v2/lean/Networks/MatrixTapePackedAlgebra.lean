import Networks.MatrixTapeDomain
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Workspace and bit factors with compatible clock-slot reordering. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Matrix Networks.MatrixClock
open scoped Matrix Kronecker

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def tensorLeft (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Matrix α α ℝ →ₐ[ℝ] Matrix (α × β) (α × β) ℝ where
  toFun A := A ⊗ₖ 1
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' A B := add_kronecker A B _
  map_mul' A B := by rw [← mul_kronecker_mul, one_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]

def tensorRight (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Matrix β β ℝ →ₐ[ℝ] Matrix (α × β) (α × β) ℝ where
  toFun B := 1 ⊗ₖ B
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_add' A B := kronecker_add _ A B
  map_mul' A B := by rw [← mul_kronecker_mul, one_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]

theorem tensorLeft_transpose (A : Matrix α α ℝ) :
    (tensorLeft α β A)ᵀ = tensorLeft α β Aᵀ := by
  change (A ⊗ₖ (1 : Matrix β β ℝ))ᵀ = Aᵀ ⊗ₖ 1
  change (kroneckerMap (· * ·) A (1 : Matrix β β ℝ))ᵀ = kroneckerMap (· * ·) Aᵀ 1
  rw [← kroneckerMap_transpose, transpose_one]

theorem tensorRight_transpose (B : Matrix β β ℝ) :
    (tensorRight α β B)ᵀ = tensorRight α β Bᵀ := by
  change ((1 : Matrix α α ℝ) ⊗ₖ B)ᵀ = 1 ⊗ₖ Bᵀ
  change (kroneckerMap (· * ·) (1 : Matrix α α ℝ) B)ᵀ = kroneckerMap (· * ·) 1 Bᵀ
  rw [← kroneckerMap_transpose, transpose_one]

theorem tensor_comm (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    tensorLeft α β A * tensorRight α β B = tensorRight α β B * tensorLeft α β A := by
  change (A ⊗ₖ 1) * (1 ⊗ₖ B) = (1 ⊗ₖ B) * (A ⊗ₖ 1)
  simp only [← mul_kronecker_mul, mul_one, one_mul]

/-- Flatten the workspace-bit product using a fixed order on the bit basis. -/
def tensorIndex (a : ℕ) (Ω : Type*) [Fintype Ω] : Fin a × Ω ≃ Fin (a * Fintype.card Ω) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin Ω)).trans finProdFinEquiv

private def swapClock (a T : ℕ) (Ω : Type*) : (Fin a × Ω) × Fin T ≃ (Fin a × Fin T) × Ω where
  toFun i := ((i.1.1, i.2), i.1.2)
  invFun i := ((i.1.1, i.2), i.1.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Move the clock slot into the workspace factor, leaving the shared bit coordinates at the right. -/
def tensorClockIndex (a T : ℕ) (Ω : Type*) [Fintype Ω] :
    Fin ((a * Fintype.card Ω) * T) ≃ Fin (a * T) × Ω :=
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongr (tensorIndex a Ω).symm (Equiv.refl _)).trans <|
      (swapClock a T Ω).trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl Ω))

@[simp] theorem tensorClockIndex_apply {a T : ℕ} {Ω : Type*} [Fintype Ω]
    (i : Fin a) (s : Fin T) (u : Ω) :
    tensorClockIndex a T Ω (finProdFinEquiv (tensorIndex a Ω (i,u), s)) =
      (finProdFinEquiv (i,s),u) := by
  simp [tensorClockIndex, swapClock]

/-- Slot-independent bit letters remain on the common bit factor after the clock order is changed. -/
theorem tensorClock_bit {a T : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Matrix Ω Ω ℝ) :
    reindexRingEquiv ℝ (tensorClockIndex a T Ω)
        (lift (a * Fintype.card Ω) T (reindexRingEquiv ℝ (tensorIndex a Ω) (tensorRight (Fin a) Ω B))) =
      tensorRight (Fin (a*T)) Ω B := by
  apply Matrix.ext
  rintro ⟨i,u⟩ ⟨j,v⟩
  obtain ⟨⟨i,s⟩, rfl⟩ := (finProdFinEquiv : Fin a × Fin T ≃ Fin (a*T)).surjective i
  obtain ⟨⟨j,t⟩, rfl⟩ := (finProdFinEquiv : Fin a × Fin T ≃ Fin (a*T)).surjective j
  change (lift _ _ _) ((tensorClockIndex a T Ω).symm (finProdFinEquiv (i,s),u))
    ((tensorClockIndex a T Ω).symm (finProdFinEquiv (j,t),v)) = _
  have he (i : Fin a) (s : Fin T) (u : Ω) :
      (tensorClockIndex a T Ω).symm (finProdFinEquiv (i,s),u) =
        finProdFinEquiv (tensorIndex a Ω (i,u),s) := by rw [← tensorClockIndex_apply i s u, Equiv.symm_apply_apply]
  rw [he, he]
  change store _ _ (fun _ => reindexRingEquiv ℝ (tensorIndex a Ω) (tensorRight (Fin a) Ω B))
      (finProdFinEquiv (tensorIndex a Ω (i,u),s)) (finProdFinEquiv (tensorIndex a Ω (j,v),t)) = _
  rw [store_apply]
  change (if s = t then (tensorRight (Fin a) Ω B) ((tensorIndex a Ω).symm (tensorIndex a Ω (i,u)))
    ((tensorIndex a Ω).symm (tensorIndex a Ω (j,v))) else 0) = _
  by_cases hs : s = t <;> by_cases hi : i = j <;>
    simp [hs, hi, tensorRight]

def workspaceLift (a : ℕ) (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    Mat a →ₐ[ℝ] Mat (a * Fintype.card Ω) :=
  (reindexAlgEquiv ℝ ℝ (tensorIndex a Ω)).toAlgHom.comp (tensorLeft (Fin a) Ω)

def bitLift (a : ℕ) (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    Matrix Ω Ω ℝ →ₐ[ℝ] Mat (a * Fintype.card Ω) :=
  (reindexAlgEquiv ℝ ℝ (tensorIndex a Ω)).toAlgHom.comp (tensorRight (Fin a) Ω)

theorem workspaceLift_transpose {a : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Mat a) : (workspaceLift a Ω A)ᵀ = workspaceLift a Ω Aᵀ := by
  change reindex _ _ (tensorLeft (Fin a) Ω A)ᵀ = reindex _ _ (tensorLeft (Fin a) Ω Aᵀ)
  rw [← tensorLeft_transpose]

theorem bitLift_transpose {a : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℝ) : (bitLift a Ω A)ᵀ = bitLift a Ω Aᵀ := by
  change reindex _ _ (tensorRight (Fin a) Ω A)ᵀ = reindex _ _ (tensorRight (Fin a) Ω Aᵀ)
  rw [← tensorRight_transpose]

end Networks.MatrixProgram.Tape
