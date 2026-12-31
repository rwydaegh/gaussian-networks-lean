import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact simultaneous bit readout by signed permutations on binary strings. -/

noncomputable section

namespace Networks.MatrixCyclicBits

open Matrix
open scoped Matrix Fin.NatCast

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]

/-- Joint coordinate basis for one binary ring of length L per index. -/
abbrev BitSpace (ι : Type*) (L : ℕ) := ι → Fin L → ZMod 2

private def rotation (p : Fin L) : Equiv.Perm (BitSpace ι L) where
  toFun a j s := a j (s + p)
  invFun a j s := a j (s - p)
  left_inv a := by ext j s; simp
  right_inv a := by ext j s; simp

private def indicator (j : ι) : BitSpace ι L :=
  fun i s => if i = j ∧ s = 0 then 1 else 0

private def flip (j : ι) : Equiv.Perm (BitSpace ι L) :=
  Equiv.addRight (indicator j)

private theorem add_self_binary (a : ZMod 2) : a + a = 0 := by
  have hz : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, hz, zero_mul]

omit [Fintype ι] in
private theorem flip_inv (j : ι) : (flip (L := L) j)⁻¹ = flip j := by
  apply inv_eq_of_mul_eq_one_left
  ext a i s
  change (a i s + indicator j i s) + indicator j i s = a i s
  rw [add_assoc, add_self_binary, add_zero]

private def parity (x : Fin L → ι → Bool) (j : ι) (a : BitSpace ι L) : ZMod 2 :=
  ∑ s, if x s j then a j (-s) else 0

variable (R : Type*) [Ring R]

private def sign (a : ZMod 2) : R := if a = 0 then 1 else -1

private theorem sign_square (a : ZMod 2) : sign R a * sign R a = 1 := by
  by_cases h : a = 0 <;> simp [sign, h]

private theorem sign_add (a b : ZMod 2) : sign R (a + b) = sign R a * sign R b := by
  have cases_binary (c : ZMod 2) : c = 0 ∨ c = 1 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases cases_binary a with rfl | rfl <;> rcases cases_binary b with rfl | rfl <;>
    simp [sign, h11]

private theorem mul_sign_comm (a : R) (b : ZMod 2) :
    a * sign R b = sign R b * a := by
  by_cases h : b = 0 <;> simp [sign, h]

/-- The basis permutation shifts all rings by the same step. -/
def shift : Matrix (BitSpace ι L) (BitSpace ι L) R :=
  (rotation (ι := ι) (1 : Fin L)).permMatrix R

/-- Flip the distinguished bit in the indicated ring. -/
def flipSign (j : ι) : Matrix (BitSpace ι L) (BitSpace ι L) R :=
  (flip j).permMatrix R

/-- The product of diagonal signs at the negated positions of the input ones. -/
def storedSign (x : Fin L → ι → Bool) (j : ι) :
    Matrix (BitSpace ι L) (BitSpace ι L) R :=
  diagonal (fun a => sign R (parity x j a))

theorem shift_orthogonal :
    (shift (ι := ι) (L := L) R)ᵀ * shift R = 1 := by
  rw [shift, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem flipSign_involution (j : ι) :
    (flipSign (L := L) R j)ᵀ = flipSign (L := L) R j ∧
      flipSign (L := L) R j * flipSign (L := L) R j = 1 := by
  constructor
  · rw [flipSign, transpose_permMatrix, flip_inv]
  · rw [flipSign, ← permMatrix_mul]
    have h : flip (L := L) j * flip j = 1 := by
      simpa only [flip_inv] using inv_mul_cancel (flip (L := L) j)
    rw [h, permMatrix_one]

omit [NeZero L] in
theorem storedSign_involution (x : Fin L → ι → Bool) (j : ι) :
    (storedSign R x j)ᵀ = storedSign R x j ∧ storedSign R x j * storedSign R x j = 1 := by
  constructor
  · rw [storedSign, diagonal_transpose]
  · simp only [storedSign, diagonal_mul_diagonal, sign_square, diagonal_one]

omit [Fintype ι] [DecidableEq ι] in
private theorem rotation_pow (p : ℕ) :
    rotation (ι := ι) (1 : Fin L) ^ p = rotation (ι := ι) (p : Fin L) := by
  induction p with
  | zero =>
    simp only [pow_zero, Nat.cast_zero]
    ext a j s
    change a j s = a j (s + 0)
    rw [add_zero]
  | succ p ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    ext a j s
    change a j ((s + (p : Fin L)) + 1) = a j (s + ((p : Fin L) + 1))
    rw [add_assoc]

private theorem perm_pow {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (p : ℕ) :
    e.permMatrix R ^ p = (e ^ p).permMatrix R := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, ih, pow_succ' e, permMatrix_mul]

private theorem shift_pow (p : ℕ) :
    (shift (ι := ι) (L := L) R) ^ p = (rotation (ι := ι) (p : Fin L)).permMatrix R := by
  rw [shift, perm_pow, rotation_pow]

private theorem transpose_shift_pow (p : ℕ) :
    ((shift (ι := ι) (L := L) R)ᵀ) ^ p =
      ((rotation (ι := ι) (p : Fin L))⁻¹).permMatrix R := by
  rw [shift, transpose_permMatrix, perm_pow, inv_pow, rotation_pow]

private theorem perm_conj_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (d : α → R) :
    p.permMatrix R * diagonal d * (p⁻¹).permMatrix R = diagonal (d ∘ p) := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.diagonal_apply, Equiv.Perm.inv_def]

omit [Fintype ι] in
private theorem parity_flip_rotation (x : Fin L → ι → Bool) (j : ι)
    (a : BitSpace ι L) (p : Fin L) :
    parity x j (rotation p (flip j a)) =
      parity x j (rotation p a) + ((x p j).toNat : ZMod 2) := by
  have heq (s : Fin L) : -s + p = 0 ↔ s = p := by
    rw [neg_add_eq_sub, sub_eq_zero, eq_comm]
  have hentry (s : Fin L) :
      (rotation p (flip j a)) j (-s) =
        (rotation p a) j (-s) + if s = p then 1 else 0 := by
    change (a j (-s + p) + (if j = j ∧ -s + p = 0 then 1 else 0)) = _
    simp only [true_and, heq, eq_self, rotation, Equiv.coe_fn_mk]
  simp only [parity, hentry, ite_add_zero, Finset.sum_add_distrib, add_right_inj]
  rw [Finset.sum_eq_single p]
  · cases x p j <;> simp [Bool.toNat]
  · intro s _ h
    simp [h]
  · simp

/-- Conjugate the stored sign by the shared shift, using its transpose as
the inverse. The value of p may exceed the ring length. -/
def shiftedSign (x : Fin L → ι → Bool) (j : ι) (p : ℕ) :
    Matrix (BitSpace ι L) (BitSpace ι L) R :=
  shift R ^ p * storedSign R x j * ((shift R)ᵀ) ^ p

private theorem shiftedSign_eq (x : Fin L → ι → Bool) (j : ι) (p : ℕ) :
    shiftedSign R x j p =
      diagonal (fun a => sign R (parity x j (rotation (p : Fin L) a))) := by
  rw [shiftedSign, shift_pow, transpose_shift_pow, storedSign, perm_conj_diagonal]
  rfl

/-- The commutator word reads the input bit at the chosen position.
The same shared shift works for all indices, over any coefficient ring. -/
theorem read_word (x : Fin L → ι → Bool) (j : ι) (p : ℕ) :
    flipSign R j * shiftedSign R x j p * flipSign R j * shiftedSign R x j p =
      ((-1 : R) ^ (x (p : Fin L) j).toNat) • 1 := by
  rw [shiftedSign_eq, flipSign]
  have hconj :
      (flip (L := L) j).permMatrix R *
        diagonal (fun a => sign R (parity x j (rotation (p : Fin L) a))) *
        (flip j).permMatrix R =
      diagonal (fun a => sign R (parity x j (rotation (p : Fin L) (flip j a)))) := by
    simpa only [flip_inv, Function.comp_def] using perm_conj_diagonal R
      (flip (L := L) j) (fun a => sign R (parity x j (rotation (p : Fin L) a)))
  rw [hconj, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
  congr 1
  funext a
  rw [parity_flip_rotation, sign_add,
    mul_sign_comm R (sign R (parity x j (rotation (p : Fin L) a))), mul_assoc,
    sign_square, mul_one]
  cases x (p : Fin L) j <;> simp [Bool.toNat, sign]

/-- The signed-permutation formula over the real numbers returns the input bit. -/
theorem read_bit_transpose (x : Fin L → ι → Bool) (j : ι) (p : ℕ) :
    (1 / 2 : ℝ) • (1 - flipSign ℝ j * shiftedSign ℝ x j p *
      flipSign ℝ j * shiftedSign ℝ x j p) = ((x (p : Fin L) j).toNat : ℝ) • 1 := by
  rw [read_word]
  cases x (p : Fin L) j
  · simp [Bool.toNat]
  · change (1 / 2 : ℝ) • (1 - (-1 : ℝ) ^ 1 • 1) = (1 : ℝ) • 1
    rw [pow_one, neg_smul, one_smul, sub_neg_eq_add,
      ← two_smul ℝ (1 : Matrix (BitSpace ι L) (BitSpace ι L) ℝ), smul_smul]
    norm_num

/-- The manuscript readout using the signed matrix power of the shared
real shift. -/
theorem read_bit_real (x : Fin L → ι → Bool) (j : ι) (p : ℕ) :
    let U : Matrix (BitSpace ι L) (BitSpace ι L) ℝ := shift ℝ
    let C := flipSign (L := L) ℝ j
    let Bp := U ^ p * storedSign ℝ x j * U ^ (-(p : ℤ))
    (1 / 2 : ℝ) • (1 - C * Bp * C * Bp) = ((x (p : Fin L) j).toNat : ℝ) • 1 := by
  dsimp only
  have hinv : (shift (ι := ι) (L := L) ℝ)⁻¹ = (shift ℝ)ᵀ :=
    Matrix.inv_eq_left_inv (shift_orthogonal (ι := ι) (L := L) ℝ)
  rw [Matrix.zpow_neg_natCast, ← Matrix.inv_pow', hinv]
  exact read_bit_transpose x j p

omit [NeZero L] in
theorem card_bitSpace : Fintype.card (BitSpace ι L) = 2 ^ (L * Fintype.card ι) := by
  simp [BitSpace, Fintype.card_pi, ZMod.card, pow_mul]

/-- Simultaneous real witnesses in the manuscript dimension, with an
arbitrary common amplification of the binary coordinate space. -/
theorem real_bit_witness (d : ℕ) (x : Fin L → ι → Bool) :
    let N := d * 2 ^ (L * Fintype.card ι)
    ∃ U : Matrix (Fin N) (Fin N) ℝ, ∃ B C : ι → Matrix (Fin N) (Fin N) ℝ,
      Uᵀ * U = 1 ∧
      (∀ j, (B j)ᵀ = B j ∧ B j * B j = 1) ∧
      (∀ j, (C j)ᵀ = C j ∧ C j * C j = 1) ∧
      ∀ p : Fin L, ∀ j,
        let Bp := U ^ p.val * B j * U ^ (-(p.val : ℤ))
        (1 / 2 : ℝ) • (1 - C j * Bp * C j * Bp) = ((x p j).toNat : ℝ) • 1 := by
  let Ω := BitSpace ι L
  let N := d * 2 ^ (L * Fintype.card ι)
  let eΩ : Ω ≃ Fin (2 ^ (L * Fintype.card ι)) :=
    (Fintype.equivFin Ω).trans (finCongr card_bitSpace)
  let e : Ω × Fin d ≃ Fin N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.refl _) eΩ).trans finProdFinEquiv)
  let copies : Matrix Ω Ω ℝ →ₐ[ℝ] Matrix (Ω × Fin d) (Ω × Fin d) ℝ :=
    { (blockDiagonalRingHom Ω (Fin d) ℝ).comp
        (Pi.constRingHom (Fin d) (Matrix Ω Ω ℝ)) with
      commutes' := fun a => by
        change blockDiagonal (fun _ : Fin d => algebraMap ℝ (Matrix Ω Ω ℝ) a) = _
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change blockDiagonal (a • (1 : Fin d → Matrix Ω Ω ℝ)) = _
        rw [blockDiagonal_smul, blockDiagonal_one] }
  let R := (reindexAlgEquiv ℝ ℝ e).toAlgHom.comp copies
  have ht (A : Matrix Ω Ω ℝ) : (R A)ᵀ = R Aᵀ := by
    change (reindex e e (blockDiagonal (fun _ : Fin d => A)))ᵀ =
      reindex e e (blockDiagonal (fun _ : Fin d => Aᵀ))
    rw [← blockDiagonal_transpose]
    rfl
  let U : Matrix Ω Ω ℝ := shift ℝ
  have hU : (R U)ᵀ * R U = 1 := by
    rw [ht, ← map_mul, shift_orthogonal, map_one]
  have hinv : (R U)⁻¹ = (R U)ᵀ := Matrix.inv_eq_left_inv hU
  have hneg (p : ℕ) : (R U) ^ (-(p : ℤ)) = R ((Uᵀ) ^ p) := by
    rw [Matrix.zpow_neg_natCast, ← Matrix.inv_pow', hinv, ht, map_pow]
  refine ⟨R U, fun j => R (storedSign ℝ x j), fun j => R (flipSign ℝ j),
      hU, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨htj, hmj⟩ := storedSign_involution ℝ x j
    constructor
    · rw [ht, htj]
    · rw [← map_mul, hmj, map_one]
  · intro j
    obtain ⟨htj, hmj⟩ := flipSign_involution (L := L) ℝ j
    constructor
    · rw [ht, htj]
    · rw [← map_mul, hmj, map_one]
  · intro p j
    dsimp only
    rw [hneg, ← map_pow, ← map_mul, ← map_mul]
    change (1 / 2 : ℝ) • (1 - R (flipSign ℝ j) * R (shiftedSign ℝ x j p.val) *
      R (flipSign ℝ j) * R (shiftedSign ℝ x j p.val)) = _
    have hp : (p.val : Fin L) = p := Fin.natCast_eq_mk p.isLt
    have hr := read_bit_transpose x j p.val
    rw [hp] at hr
    simpa only [map_mul, map_one, map_sub, map_smul] using congrArg R hr

end Networks.MatrixCyclicBits

#print axioms Networks.MatrixCyclicBits.read_word
#print axioms Networks.MatrixCyclicBits.read_bit_real
#print axioms Networks.MatrixCyclicBits.real_bit_witness
