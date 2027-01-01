import Networks.MatrixTapePackedAlgebra
import Networks.MatrixCyclicBits
import Networks.MatrixPrinted

/-! The shared bit ring in the projection-letter convention of the printer. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Matrix Networks.MatrixClock Networks.MatrixCyclicBits Networks.MatrixPrinted
open scoped Matrix Fin.NatCast

variable {d k B a : ℕ} [NeZero B]

abbrev BitBasis (d k B : ℕ) := BitSpace (Fin d × Fin k) B

/-- Convert a self-adjoint involution into the projection onto its +1 space. -/
def signProjection {α : Type*} [DecidableEq α] (S : Matrix α α ℝ) : Matrix α α ℝ :=
  (1 / 2 : ℝ) • (1 + S)

theorem signProjection_projection {α : Type*} [Fintype α] [DecidableEq α]
    {S : Matrix α α ℝ} (ht : Sᵀ = S) (hs : S * S = 1) :
    Capacity.Edge.IsProjection (signProjection S) := by
  constructor
  · simp [signProjection, transpose_smul, transpose_add, ht]
  · simp only [signProjection, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, one_mul, mul_one, hs]
    module

theorem real_sign_projection {α : Type*} [DecidableEq α] (S : Matrix α α ℝ) :
    (2 : ℝ) • signProjection S - 1 = S := by
  rw [signProjection, smul_smul]
  norm_num

def bitB (x : Fin B → Fin d × Fin k → Bool) (j : Fin d) (r : Fin k) :
    Matrix (BitBasis d k B) (BitBasis d k B) ℝ :=
  signProjection (storedSign ℝ x (j,r))

def bitC (j : Fin d) (r : Fin k) : Matrix (BitBasis d k B) (BitBasis d k B) ℝ :=
  signProjection (flipSign ℝ (j,r))

def bitU (d k B : ℕ) [NeZero B] : Matrix (BitBasis d k B) (BitBasis d k B) ℝ :=
  shift ℝ

theorem bitB_projection (x : Fin B → Fin d × Fin k → Bool) (j : Fin d) (r : Fin k) :
    Capacity.Edge.IsProjection (bitB x j r) := by
  obtain ⟨ht, hs⟩ := storedSign_involution ℝ x (j,r)
  exact signProjection_projection ht hs

theorem bitC_projection (j : Fin d) (r : Fin k) :
    Capacity.Edge.IsProjection (bitC (B := B) j r) := by
  obtain ⟨ht, hs⟩ := flipSign_involution (L := B) ℝ (j,r)
  exact signProjection_projection ht hs

theorem bitU_unitary : (bitU d k B)ᵀ * bitU d k B = 1 := shift_orthogonal ℝ

theorem mapped_projection {α : Type*} [Fintype α] [DecidableEq α]
    {f : Matrix α α ℝ →ₐ[ℝ] Mat a} (hf : ∀ X, (f X)ᵀ = f Xᵀ)
    {P : Matrix α α ℝ} (hP : Capacity.Edge.IsProjection P) : Capacity.Edge.IsProjection (f P) := by
  constructor
  · rw [hf, hP.1]
  · rw [← map_mul, hP.2]

theorem mapped_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {f : Matrix α α ℝ →ₐ[ℝ] Mat a} (hf : ∀ X, (f X)ᵀ = f Xᵀ)
    {U : Matrix α α ℝ} (hU : Uᵀ * U = 1) : (f U)ᵀ * f U = 1 := by
  rw [hf, ← map_mul, hU, map_one]

/-- At every position of the ring the readout is the specified scalar bit,
also after tensoring with a workspace. -/
theorem lifted_bit (x : Fin B → Fin d × Fin k → Bool) (l : Fin B) (j : Fin d) (r : Fin k) :
    MatrixReadBits.bit 1 (sign (bitLift a (BitBasis d k B) (bitB x j r)))
      (sign (bitLift a (BitBasis d k B) (bitC j r))) (bitLift a (BitBasis d k B) (bitU d k B)) l.val =
        (if x l (j,r) then 1 else 0) := by
  let R := bitLift a (BitBasis d k B)
  have he (S : Matrix (BitBasis d k B) (BitBasis d k B) ℝ) : sign (R (signProjection S)) = R S := by
    unfold sign
    rw [← map_smul, ← map_one R, ← map_sub, real_sign_projection]
  have h := read_bit_transpose x (j,r) l.val
  rw [Fin.natCast_eq_mk l.isLt] at h
  have hh := congrArg R h
  change MatrixReadBits.bit 1 (sign (R (bitB x j r))) (sign (R (bitC j r))) (R (bitU d k B)) l.val = _
  rw [bitB, bitC, he, he]
  unfold MatrixReadBits.bit MatrixReadBits.shiftedSign
  rw [bitLift_transpose]
  cases hx : x l (j,r) <;>
    simpa [R, bitU, MatrixCyclicBits.shiftedSign, hx, Bool.toNat, pow_two, Matrix.mul_assoc] using hh

end Networks.MatrixProgram.Tape
