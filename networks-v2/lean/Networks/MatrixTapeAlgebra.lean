import Networks.MatrixSyntax
import Networks.DoveOrthogonal
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Matrix.Order

/-! Block diagonal storage and the exact cyclic clock shift. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Networks.MatrixClock
open Matrix
open scoped Matrix Fin.NatCast

/-- Put one matrix on each clock slot. The ambient indexing is the product
of the underlying workspace and the clock. -/
def store (d T : ℕ) : (Fin T → Mat d) →+* Mat (d * T) :=
  (reindexRingEquiv ℝ (finProdFinEquiv : Fin d × Fin T ≃ Fin (d * T))).toRingHom.comp
    (blockDiagonalRingHom (Fin d) (Fin T) ℝ)

@[simp] theorem store_apply {d T : ℕ} (A : Fin T → Mat d)
    (i j : Fin d) (s t : Fin T) :
    store d T A (finProdFinEquiv (i, s)) (finProdFinEquiv (j, t)) =
      if s = t then A s i j else 0 := by
  change blockDiagonal A (finProdFinEquiv.symm (finProdFinEquiv (i, s)))
      (finProdFinEquiv.symm (finProdFinEquiv (j, t))) = _
  simp only [Equiv.symm_apply_apply, blockDiagonal_apply]

@[simp] theorem store_smul {d T : ℕ} (c : ℝ) (A : Fin T → Mat d) :
    store d T (c • A) = c • store d T A := by
  change reindexRingEquiv ℝ finProdFinEquiv (blockDiagonal (c • A)) = _
  rw [blockDiagonal_smul]
  rfl

@[simp] theorem store_transpose {d T : ℕ} (A : Fin T → Mat d) :
    (store d T A)ᵀ = store d T (fun s => (A s)ᵀ) := by
  change reindexRingEquiv ℝ finProdFinEquiv (blockDiagonal A)ᵀ = _
  rw [blockDiagonal_transpose]
  rfl

@[simp] theorem store_adjoint {d T : ℕ} (A : Fin T → Mat d) :
    (store d T A)ᴴ = store d T (fun s => (A s)ᴴ) := by
  simp only [conjTranspose_eq_transpose_of_trivial, store_transpose]

/-- A fixed letter occupies every clock slot. -/
def lift (d T : ℕ) : Mat d →+* Mat (d * T) :=
  (store d T).comp (Pi.constRingHom (Fin T) (Mat d))

@[simp] theorem lift_adjoint {d T : ℕ} (X : Mat d) :
    (lift d T X)ᴴ = lift d T Xᴴ := store_adjoint _

@[simp] theorem lift_smul {d T : ℕ} (c : ℝ) (X : Mat d) :
    lift d T (c • X) = c • lift d T X := by
  change store d T (fun _ : Fin T => c • X) = c • store d T (fun _ : Fin T => X)
  exact store_smul c (fun _ : Fin T => X)

theorem store_projection {d T : ℕ} {A : Fin T → Mat d}
    (hA : ∀ s, Capacity.Edge.IsProjection (A s)) : Capacity.Edge.IsProjection (store d T A) := by
  constructor
  · rw [store_transpose]
    exact congrArg (store d T) (funext fun s => (hA s).1)
  · rw [← map_mul]
    exact congrArg (store d T) (funext fun s => (hA s).2)

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Positive semidefiniteness can be checked in each slot. -/
theorem store_psd {d T : ℕ} {A : Fin T → Mat d}
    (hA : ∀ s, (A s).PosSemidef) : (store d T A).PosSemidef := by
  classical
  choose G hG using fun s => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA s).nonneg
  have heq : A = (fun s => (G s)ᴴ) * G := by
    funext s
    simpa only [Pi.mul_apply, star_eq_conjTranspose] using hG s
  rw [heq, map_mul, ← store_adjoint]
  exact posSemidef_conjTranspose_mul_self _

open scoped Matrix.Norms.L2Operator in
/-- The block matrix is a contraction if each stored matrix is. -/
theorem store_contract {d T : ℕ} {A : Fin T → Mat d}
    (hA : ∀ s, Contraction (A s)) : Contraction (store d T A) := by
  have hp := store_psd (fun s => (Dove.isContraction_iff_norm_le_one (A s)).mpr (hA s))
  change (store d T (1 - (fun s => (A s)ᵀ) * A)).PosSemidef at hp
  rw [map_sub, map_one, map_mul, ← store_transpose] at hp
  exact (Dove.isContraction_iff_norm_le_one _).mp hp

open scoped Matrix.Norms.L2Operator in
theorem scalar_contract {d : ℕ} {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
    Contraction (a • (1 : Mat d)) := by
  change ‖a • (1 : Mat d)‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀]
  simpa only [opNorm, one_mul] using mul_le_mul h₁ (contraction_one (N := d))
    (norm_nonneg (1 : Mat d)) zero_le_one

theorem lift_contract {d T : ℕ} {X : Mat d} (hX : Contraction X) : Contraction (lift d T X) :=
  store_contract (fun _ => hX)

private def forward (d T : ℕ) [NeZero T] : Equiv.Perm (Fin (d * T)) :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin d)) (Equiv.addRight (1 : Fin T)))).trans
    finProdFinEquiv

private theorem forward_apply {d T : ℕ} [NeZero T] (i : Fin d) (s : Fin T) :
    forward d T (finProdFinEquiv (i, s)) = finProdFinEquiv (i, s + 1) := by
  simp [forward]

/-- The forward cyclic permutation of the clock slot, fixing the workspace. -/
def clockShift (d T : ℕ) [NeZero T] : Mat (d * T) := Equiv.Perm.permMatrix ℝ ((forward d T)⁻¹)

private theorem clockShift_transpose (d T : ℕ) [NeZero T] :
    (clockShift d T)ᵀ = (forward d T).permMatrix ℝ := by
  simp [clockShift, Equiv.Perm.inv_def]

@[simp] theorem clockShift_unitary (d T : ℕ) [NeZero T] :
    (clockShift d T)ᵀ * clockShift d T = 1 := by
  rw [clockShift_transpose, clockShift, ← permMatrix_mul]
  change ((forward d T)⁻¹ * forward d T).permMatrix ℝ = 1
  simp

open scoped Matrix.Norms.L2Operator in
theorem clockShift_contract (d T : ℕ) [NeZero T] : Contraction (clockShift d T) :=
  Matrix.permMatrix_l2_opNorm_le ((forward d T)⁻¹)

/-- An update by conjugation reads the next slot, with wraparound. -/
@[simp] theorem clockShift_advance {d T : ℕ} [NeZero T] (A : Fin T → Mat d) :
    (clockShift d T)ᵀ * store d T A * clockShift d T = store d T (fun s => A (s + 1)) := by
  rw [clockShift_transpose, clockShift, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  apply Matrix.ext
  intro i j
  obtain ⟨⟨i, s⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin T ≃ Fin (d * T)).surjective i
  obtain ⟨⟨j, t⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin T ≃ Fin (d * T)).surjective j
  change store d T A (forward d T (finProdFinEquiv (i, s))) (forward d T (finProdFinEquiv (j, t))) = _
  simp only [forward_apply, store_apply, add_left_inj]

theorem lift_commutes {d T : ℕ} [NeZero T] (A : Mat d) :
    lift d T A * clockShift d T = clockShift d T * lift d T A := by
  have h := clockShift_advance (fun _ : Fin T => A)
  change (clockShift d T)ᵀ * lift d T A * clockShift d T = lift d T A at h
  have hu : clockShift d T * (clockShift d T)ᵀ = 1 := mul_eq_one_comm.mp (clockShift_unitary d T)
  have heq := congrArg (fun X => clockShift d T * X) h
  simpa only [← mul_assoc, hu, one_mul] using heq

end Networks.MatrixProgram.Tape
