import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! The magic square used to encode anticommuting signs in Dove's affine-row test. -/

namespace Networks.Dove

/-- The row and column relations of the magic square. The last column has
product `-1`, while the other five products are `1`. -/
structure MagicSquare (R : Type*) [Ring R] where
  entry : Fin 3 → Fin 3 → R
  square : ∀ i j, entry i j * entry i j = 1
  rowComm : ∀ i j k, Commute (entry i j) (entry i k)
  colComm : ∀ i j k, Commute (entry i k) (entry j k)
  rowProduct : ∀ i, entry i 0 * entry i 1 * entry i 2 = 1
  colProduct : ∀ j, entry 0 j * entry 1 j * entry 2 j = if j = 2 then -1 else 1

namespace MagicSquare

variable {R S : Type*} [Ring R] [Ring S]

/-- The relations are preserved by any unital ring map, including a quotient map. -/
def map (M : MagicSquare R) (f : R →+* S) : MagicSquare S where
  entry i j := f (M.entry i j)
  square i j := by simpa only [map_mul, map_one] using congrArg f (M.square i j)
  rowComm i j k := by
    change f (M.entry i j) * f (M.entry i k) = f (M.entry i k) * f (M.entry i j)
    simpa only [map_mul] using congrArg f (M.rowComm i j k).eq
  colComm i j k := by
    change f (M.entry i k) * f (M.entry j k) = f (M.entry j k) * f (M.entry i k)
    simpa only [map_mul] using congrArg f (M.colComm i j k).eq
  rowProduct i := by
    simpa only [map_mul, map_one] using congrArg f (M.rowProduct i)
  colProduct j := by
    by_cases h : j = 2
    · simpa only [ite_eq_left h, map_mul, map_neg, map_one] using congrArg f (M.colProduct j)
    · simpa only [ite_eq_right h, map_mul, map_one] using congrArg f (M.colProduct j)

private theorem eq_of_mul_eq_one_of_sq {x y : R} (hy : y * y = 1) (h : x * y = 1) :
    x = y := calc
  x = (x * y) * y := by rw [mul_assoc, hy, mul_one]
  _ = y := by rw [h, one_mul]

private theorem eq_neg_of_mul_eq_neg_one_of_sq {x y : R} (hy : y * y = 1)
    (h : x * y = -1) : x = -y := calc
  x = (x * y) * y := by rw [mul_assoc, hy, mul_one]
  _ = -y := by rw [h, neg_mul, one_mul]

/-- The off-diagonal entries of the upper left square anticommute. This
calculation uses polynomial identities over an arbitrary ring. -/
theorem anticommute (M : MagicSquare R) :
    M.entry 0 1 * M.entry 1 0 = -(M.entry 1 0 * M.entry 0 1) := by
  let a := M.entry 0 0
  let b := M.entry 0 1
  let c := M.entry 1 0
  let d := M.entry 1 1
  have he : a * b = M.entry 0 2 := eq_of_mul_eq_one_of_sq (M.square 0 2) (M.rowProduct 0)
  have hf : c * d = M.entry 1 2 := eq_of_mul_eq_one_of_sq (M.square 1 2) (M.rowProduct 1)
  have hg : a * c = M.entry 2 0 :=
    eq_of_mul_eq_one_of_sq (M.square 2 0) (by simpa using M.colProduct 0)
  have hh : b * d = M.entry 2 1 :=
    eq_of_mul_eq_one_of_sq (M.square 2 1) (by simpa using M.colProduct 1)
  have ht : (a * c) * (b * d) = M.entry 2 2 := by
    rw [hg, hh]
    exact eq_of_mul_eq_one_of_sq (M.square 2 2) (M.rowProduct 2)
  have hneg : (a * b) * (c * d) = -M.entry 2 2 := by
    rw [he, hf]
    exact eq_neg_of_mul_eq_neg_one_of_sq (M.square 2 2) (by simpa using M.colProduct 2)
  have habcd : a * (b * c) * d = a * (-(c * b)) * d := by
    simpa only [mul_assoc, mul_neg, neg_mul] using hneg.trans (congrArg Neg.neg ht.symm)
  have hleft := congrArg (fun x => a * x) habcd
  have ha : a * a = 1 := M.square 0 0
  have hd : d * d = 1 := M.square 1 1
  have hbcd : (b * c) * d = (-(c * b)) * d := by
    simpa only [← mul_assoc, ha, one_mul] using hleft
  simpa only [mul_assoc, hd, mul_one] using congrArg (fun x => x * d) hbcd

/-- Two real qubits in basis order `00, 01, 10, 11`, with entries first given
over the integers. The upper left entries are `X ⊗ I, I ⊗ X, I ⊗ Z, Z ⊗ I`
in row order, where `X` flips the bit and `Z` changes the sign of `1`. -/
private def liftEntries : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0],
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
      !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
    ![!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1],
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
      !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]],
    ![!![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0],
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0],
      !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0]]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private def integralLift : MagicSquare (Matrix (Fin 4) (Fin 4) ℤ) where
  entry := liftEntries
  square := by intro i j; fin_cases i <;> fin_cases j <;> decide
  rowComm := by
    intro i j k
    change liftEntries i j * liftEntries i k = liftEntries i k * liftEntries i j
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  colComm := by
    intro i j k
    change liftEntries i k * liftEntries j k = liftEntries j k * liftEntries i k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  rowProduct := by intro i; fin_cases i <;> decide
  colProduct := by intro j; fin_cases j <;> decide

/-- Exact real magic-square lift on two qubits. -/
noncomputable def realLift : MagicSquare (Matrix (Fin 4) (Fin 4) ℝ) :=
  integralLift.map (Int.castRingHom ℝ).mapMatrix

theorem realLift_isHermitian (i j : Fin 3) : (realLift.entry i j).IsHermitian := by
  have h : (liftEntries i j).transpose = liftEntries i j := by
    fin_cases i <;> fin_cases j <;> decide
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext u v
  exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℤ => (A u v : ℝ)) h

end MagicSquare

open scoped Matrix RealInnerProductSpace

private theorem projection_extension_linear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D P Q : Module.End ℝ E) (hd : D * D = D) (hds : D.IsSymmetric) (hps : P.IsSymmetric)
    (hpq : P * Q = 0) (hpdq : P * D * Q = 0) :
    ∃ H : Module.End ℝ E, H.IsSymmetric ∧ H * H = H ∧ H * P = 0 ∧ H * Q = Q ∧ H * D = D * H := by
  let U := LinearMap.range (D * Q)
  let V := LinearMap.range ((1 - D) * Q)
  let W := U ⊔ V
  have hd_apply (x : E) : D (D x) = D x := DFunLike.congr_fun hd x
  have hker : W ≤ LinearMap.ker P := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun hpdq x
    · rintro _ ⟨x, rfl⟩
      change P (Q x - D (Q x)) = 0
      rw [map_sub]
      change (P * Q) x - (P * D * Q) x = 0
      simp only [hpq, hpdq, LinearMap.zero_apply, sub_self]
  have hQ (x : E) : Q x ∈ W := by
    have hu : D (Q x) ∈ U := ⟨x, rfl⟩
    have hv : Q x - D (Q x) ∈ V := ⟨x, rfl⟩
    rw [← sub_add_cancel (Q x) (D (Q x))]
    exact W.add_mem (Submodule.mem_sup_right hv) (Submodule.mem_sup_left hu)
  have hD : W ≤ W.comap D := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      change D (D (Q x)) ∈ W
      rw [hd_apply]
      exact Submodule.mem_sup_left ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      change D (Q x - D (Q x)) ∈ W
      rw [map_sub, hd_apply, sub_self]
      exact W.zero_mem
  refine ⟨W.starProjection.toLinearMap, W.starProjection_isSymmetric, ?_, ?_, ?_, ?_⟩
  · exact (W.isSymmetricProjection_starProjection).isIdempotentElem
  · ext x
    change W.starProjection (P x) = 0
    apply (Submodule.starProjection_apply_eq_zero_iff W).mpr
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hpw : P w = 0 := hker hw
    rw [← hps w x, hpw]
    simp
  · ext x
    change W.starProjection (Q x) = Q x
    exact Submodule.starProjection_eq_self_iff.mpr (hQ x)
  · ext x
    change W.starProjection (D x) = D (W.starProjection x)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hD (W.starProjection_apply_mem x)) ?_
    intro w hw
    rw [← map_sub, hds]
    exact Submodule.starProjection_inner_eq_zero (K := W) x (D w) (hD hw)

/-- The projection onto the sum of the ranges of `D * Q` and `(1 - D) * Q`
contains the range of `Q`, annihilates `P`, and commutes with `D`. -/
theorem exists_projection_extension {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D P Q : Matrix ι ι ℝ) (hd : D * D = D) (hds : D.IsHermitian) (hps : P.IsHermitian)
    (hpq : P * Q = 0) (hpdq : P * D * Q = 0) :
    ∃ H : Matrix ι ι ℝ, H.IsHermitian ∧ H * H = H ∧ H * P = 0 ∧ H * Q = Q ∧
      H * D = D * H := by
  let f : Matrix ι ι ℝ ≃ₐ[ℝ] Module.End ℝ (EuclideanSpace ℝ ι) := Matrix.toLpLinAlgEquiv 2
  have hd' : f D * f D = f D := by simpa only [map_mul] using congrArg f hd
  have hds' : (f D).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hds
  have hps' : (f P).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hps
  have hpq' : f P * f Q = 0 := by simpa only [map_mul, map_zero] using congrArg f hpq
  have hpdq' : f P * f D * f Q = 0 := by
    simpa only [map_mul, map_zero] using congrArg f hpdq
  obtain ⟨H, hs, hh, hp, hq, hc⟩ :=
    projection_extension_linear (f D) (f P) (f Q) hd' hds' hps' hpq' hpdq'
  refine ⟨f.symm H, Matrix.isSymmetric_toEuclideanLin_iff.mp ?_, ?_, ?_, ?_, ?_⟩
  · change (f (f.symm H)).IsSymmetric
    rwa [f.apply_symm_apply]
  · apply f.injective
    simpa only [map_mul, f.apply_symm_apply] using hh
  · apply f.injective
    simpa only [map_mul, map_zero, f.apply_symm_apply] using hp
  · apply f.injective
    simpa only [map_mul, f.apply_symm_apply] using hq
  · apply f.injective
    simpa only [map_mul, f.apply_symm_apply] using hc

#print axioms MagicSquare.anticommute
#print axioms MagicSquare.realLift
#print axioms MagicSquare.realLift_isHermitian
#print axioms exists_projection_extension

end Networks.Dove
