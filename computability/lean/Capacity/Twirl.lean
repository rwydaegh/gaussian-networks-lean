import Capacity.Register
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Averaging permutations of the repetition register. -/

namespace Capacity.Twirl

open Matrix
open scoped BigOperators

noncomputable section

variable {I A K G : Type*}

local notation "Idx" => I × A × K
local notation "Mat" => Matrix (I × A × K) (I × A × K) ℝ

/-- Apply a permutation to the repetition coordinate alone. -/
def repetitionPerm (p : Equiv.Perm A) : Equiv.Perm Idx :=
  Equiv.prodCongr (Equiv.refl I) (Equiv.prodCongr p (Equiv.refl K))

variable [Group G] (ρ : G →* Equiv.Perm A)

/-- Simultaneous permutation of row and column repetitions. -/
def permute (g : G) (P : Mat) : Mat :=
  P.submatrix (repetitionPerm (ρ g)) (repetitionPerm (ρ g))

@[simp] theorem permute_apply (g : G) (P : Mat) (i j : I) (a b : A) (x y : K) :
    permute ρ g P (i, a, x) (j, b, y) = P (i, ρ g a, x) (j, ρ g b, y) :=
  rfl

theorem permute_eq_conjugation [Fintype I] [Fintype A] [Fintype K]
    [DecidableEq I] [DecidableEq A] [DecidableEq K] (g : G) (P : Mat) :
    permute ρ g P = (repetitionPerm (I := I) (K := K) (ρ g)).permMatrix ℝ * P *
      ((repetitionPerm (I := I) (K := K) (ρ g)).permMatrix ℝ)ᵀ := by
  rw [transpose_permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  rfl

variable [Fintype G]

/-- The arithmetic mean of the permutation conjugates. -/
def average (P : Mat) : Mat :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, permute ρ g P

theorem average_apply (P : Mat) (p q : Idx) :
    average ρ P p q = (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, permute ρ g P p q := by
  simp only [average, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

private theorem inverse_card_mul_card : (Fintype.card G : ℝ)⁻¹ * Fintype.card G = 1 :=
  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem permute_average (h : G) (P : Mat) :
    permute ρ h (average ρ P) = average ρ P := by
  ext ⟨i, a, x⟩ ⟨j, b, y⟩
  simp only [permute_apply, average_apply]
  congr 1
  have hright (g : G) : Equiv.mulRight h g = g * h := rfl
  simpa only [hright, map_mul, Equiv.Perm.mul_apply] using
    Equiv.sum_comp (Equiv.mulRight h) (fun g : G => P (i, ρ g a, x) (j, ρ g b, y))

theorem average_eq_self_of_invariant (P : Mat) (hP : ∀ g, permute ρ g P = P) :
    average ρ P = P := by
  simp only [average, hP, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    ← mul_smul]
  change ((Fintype.card G : ℝ)⁻¹ * Fintype.card G) • P = P
  rw [inverse_card_mul_card, one_smul]

theorem average_average (P : Mat) : average ρ (average ρ P) = average ρ P :=
  average_eq_self_of_invariant ρ _ fun g => permute_average ρ g P

omit [Fintype G] in
/-- Double transitivity makes an invariant matrix constant on each of the
equal and distinct repetition pairs. -/
theorem exists_invariantMatrix [DecidableEq A] (a₀ : A)
    (htrans : ∀ a b : A, ∃ g : G, ρ g a = b)
    (hpair : ∀ a b c d : A, a ≠ b → c ≠ d → ∃ g : G, ρ g a = c ∧ ρ g b = d)
    (P : Mat) (hP : ∀ g, permute ρ g P = P) :
    ∃ D F : I → I → Matrix K K ℝ, P = Register.invariantMatrix D F := by
  classical
  let D : I → I → Matrix K K ℝ := fun i j x y => P (i, a₀, x) (j, a₀, y)
  by_cases h : ∃ a b : A, a ≠ b
  · obtain ⟨a₁, b₁, hab⟩ := h
    let F : I → I → Matrix K K ℝ := fun i j x y => P (i, a₁, x) (j, b₁, y)
    refine ⟨D, F, ?_⟩
    ext ⟨i, a, x⟩ ⟨j, b, y⟩
    by_cases he : a = b
    · subst b
      obtain ⟨g, hg⟩ := htrans a₀ a
      simpa only [permute_apply, hg, Register.invariantMatrix, ↓reduceIte, D] using
        congrArg (fun M : Mat => M (i, a₀, x) (j, a₀, y)) (hP g)
    · obtain ⟨g, hg, hg'⟩ := hpair a₁ b₁ a b hab he
      simpa only [permute_apply, hg, hg', Register.invariantMatrix, ite_eq_right he, F] using
        congrArg (fun M : Mat => M (i, a₁, x) (j, b₁, y)) (hP g)
  · refine ⟨D, 0, ?_⟩
    ext ⟨i, a, x⟩ ⟨j, b, y⟩
    have same (u v : A) : u = v := Classical.not_not.mp fun huv => h ⟨u, v, huv⟩
    rw [same a a₀, same b a₀]
    simp only [Register.invariantMatrix, ↓reduceIte, D]

theorem average_invariantMatrix [DecidableEq A] (a₀ : A)
    (htrans : ∀ a b : A, ∃ g : G, ρ g a = b)
    (hpair : ∀ a b c d : A, a ≠ b → c ≠ d → ∃ g : G, ρ g a = c ∧ ρ g b = d)
    (P : Mat) :
    ∃ D F : I → I → Matrix K K ℝ, average ρ P = Register.invariantMatrix D F :=
  exists_invariantMatrix ρ a₀ htrans hpair _ fun g => permute_average ρ g P

theorem average_posSemidef (P : Mat) (hP : P.PosSemidef) :
    (average ρ P).PosSemidef :=
  (Matrix.posSemidef_sum Finset.univ fun g _ => hP.submatrix (repetitionPerm (ρ g))).smul
    (inv_nonneg.mpr (Nat.cast_nonneg _))

variable [DecidableEq I] [DecidableEq A] [DecidableEq K]

theorem average_one : average ρ (1 : Mat) = 1 :=
  average_eq_self_of_invariant ρ 1 fun _ => Matrix.submatrix_one_equiv _

omit [DecidableEq I] [DecidableEq A] [DecidableEq K] in
theorem average_sub (P Q : Mat) : average ρ (P - Q) = average ρ P - average ρ Q := by
  ext p q
  simp [average_apply, permute, Finset.sum_sub_distrib, mul_sub]

theorem average_posContraction_of_posContraction (P : Mat)
    (hP : P.PosSemidef) (hPc : (1 - P).PosSemidef) :
    (average ρ P).PosSemidef ∧ (1 - average ρ P).PosSemidef := by
  refine ⟨average_posSemidef ρ P hP, ?_⟩
  simpa only [average_sub, average_one] using average_posSemidef ρ (1 - P) hPc

variable [Fintype I] [Fintype A] [Fintype K]

theorem average_posContraction (P : Mat) (hs : Pᵀ = P) (hi : P * P = P) :
    (average ρ P).PosSemidef ∧ (1 - average ρ P).PosSemidef := by
  apply average_posContraction_of_posContraction
  · simpa only [conjTranspose_eq_transpose_of_trivial, hs, hi] using
      Matrix.posSemidef_conjTranspose_mul_self P
  · have hc : (1 - P) * (1 - P) = 1 - P := by
      rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, hi, sub_self, sub_zero]
    have ht : (1 - P)ᴴ = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_eq_transpose_of_trivial, hs]
    have hp : ((1 - P)ᴴ * (1 - P)).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self (1 - P)
    rwa [ht, hc] at hp

private def retain (P : Mat) : Mat :=
  fun p q => if p.1 = q.1 ∧ p.2.1 = q.2.1 then P p q else 0

private def coordinateMask (u : I × A) : Mat :=
  Matrix.diagonal fun p => if (p.1, p.2.1) = u then 1 else 0

private theorem retain_posSemidef (P : Mat) (hP : P.PosSemidef) :
    (retain P).PosSemidef := by
  have he : retain P =
      ∑ u : I × A, (coordinateMask u)ᴴ * P * coordinateMask u := by
    ext p q
    simp only [retain, coordinateMask, conjTranspose_eq_transpose_of_trivial,
      diagonal_transpose, Matrix.sum_apply, mul_diagonal, diagonal_mul]
    by_cases h : (p.1, p.2.1) = (q.1, q.2.1)
    · have h' : p.1 = q.1 ∧ p.2.1 = q.2.1 := Prod.mk.inj h
      rw [ite_eq_left h']
      simp [← h]
    · rw [ite_eq_right (fun he => h (Prod.ext he.1 he.2))]
      symm
      apply Finset.sum_eq_zero
      intro u _
      by_cases hp : (p.1, p.2.1) = u
      · have hq : (q.1, q.2.1) ≠ u := fun hq => h (hp.trans hq.symm)
        simp [hp, hq]
      · simp [hp]
  rw [he]
  exact Matrix.posSemidef_sum Finset.univ fun u _ =>
    hP.conjTranspose_mul_mul_same (coordinateMask u)

omit [Fintype I] [Fintype A] [Fintype K] in
private theorem retain_complement (P : Mat) : retain (1 - P) = 1 - retain P := by
  ext p q
  simp only [retain, Matrix.sub_apply]
  by_cases h : p.1 = q.1 ∧ p.2.1 = q.2.1
  · simp [h]
  · have hpq : p ≠ q := fun hpq => h ⟨congrArg Prod.fst hpq, congrArg (Prod.fst ∘ Prod.snd) hpq⟩
    simp [h, Matrix.one_apply_ne hpq]

/-- Retaining the principal blocks of the invariant matrix preserves positivity
of both the matrix and its complement. -/
theorem register_posContraction (D F : I → I → Matrix K K ℝ)
    (hT : (Register.invariantMatrix (A := A) D F).PosSemidef)
    (hTc : (1 - Register.invariantMatrix (A := A) D F).PosSemidef) :
    (Register.registerMatrix (A := A) D).PosSemidef ∧
      (1 - Register.registerMatrix (A := A) D).PosSemidef := by
  have he : retain (Register.invariantMatrix (A := A) D F) = Register.registerMatrix D := by
    ext ⟨i, a, x⟩ ⟨j, b, y⟩
    by_cases h : i = j ∧ a = b
    · obtain ⟨rfl, rfl⟩ := h
      simp [retain, Register.invariantMatrix, Register.registerMatrix]
    · simp [retain, Register.registerMatrix, h]
  rw [← he, ← retain_complement]
  exact ⟨retain_posSemidef _ hT, retain_posSemidef _ hTc⟩

/-- The unnormalized real Frobenius pairing. -/
def frobeniusPair {L : Type*} [Fintype L] (P Q : Matrix L L ℝ) : ℝ :=
  ∑ p, ∑ q, P p q * Q p q

theorem frobeniusPair_sub_left {L : Type*} [Fintype L] (P Q R : Matrix L L ℝ) :
    frobeniusPair (P - Q) R = frobeniusPair P R - frobeniusPair Q R := by
  simp only [frobeniusPair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq I] [DecidableEq A] [DecidableEq K] [Fintype G] in
theorem frobeniusPair_permute (g : G) (P Q : Mat) :
    frobeniusPair (permute ρ g P) (permute ρ g Q) = frobeniusPair P Q := by
  let e : Equiv.Perm Idx := repetitionPerm (ρ g)
  change (∑ p, ∑ q, P (e p) (e q) * Q (e p) (e q)) = ∑ p, ∑ q, P p q * Q p q
  calc
    _ = ∑ p, ∑ q, P (e p) q * Q (e p) q :=
      Finset.sum_congr rfl fun p _ => Equiv.sum_comp e (fun q => P (e p) q * Q (e p) q)
    _ = _ := Equiv.sum_comp e fun p => ∑ q, P p q * Q p q

omit [DecidableEq I] [DecidableEq A] [DecidableEq K] in
theorem average_frobeniusPair (P Q : Mat) (hQ : ∀ g, permute ρ g Q = Q) :
    frobeniusPair (average ρ P) Q = frobeniusPair P Q := by
  have havg : frobeniusPair (average ρ P) Q =
      (Fintype.card G : ℝ)⁻¹ * ∑ g, frobeniusPair (permute ρ g P) Q := by
    simp only [frobeniusPair, average_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ p : Idx, ∑ g : G, ∑ q : Idx, permute ρ g P p q * Q p q :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have h (g : G) : frobeniusPair (permute ρ g P) Q = frobeniusPair P Q := by
    simpa only [hQ g] using frobeniusPair_permute ρ g P Q
  rw [havg]
  simp only [h, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  change ((Fintype.card G : ℝ)⁻¹ * Fintype.card G) * frobeniusPair P Q = _
  rw [inverse_card_mul_card, one_mul]

omit [DecidableEq I] [DecidableEq A] [DecidableEq K] in
/-- The averaging residual is orthogonal to the invariant matrices. -/
theorem average_residual_orthogonal (P Q : Mat) (hQ : ∀ g, permute ρ g Q = Q) :
    frobeniusPair (P - average ρ P) Q = 0 := by
  rw [frobeniusPair_sub_left, average_frobeniusPair ρ P Q hQ, sub_self]

omit [Fintype G] [Fintype I] [Fintype A] [Fintype K] [DecidableEq K] in
theorem permute_registerMatrix (g : G) (D : I → I → Matrix K K ℝ) :
    permute ρ g (Register.registerMatrix (A := A) D) = Register.registerMatrix D := by
  ext ⟨i, a, x⟩ ⟨j, b, y⟩
  simp only [permute_apply, Register.registerMatrix, EmbeddingLike.apply_eq_iff_eq]

omit [DecidableEq K] in
private theorem invariant_register_residual_orthogonal (D F B : I → I → Matrix K K ℝ) :
    frobeniusPair (Register.invariantMatrix (A := A) D F - Register.registerMatrix D)
      (Register.registerMatrix B) = 0 := by
  apply Finset.sum_eq_zero
  intro ⟨i, a, x⟩ _
  apply Finset.sum_eq_zero
  intro ⟨j, b, y⟩ _
  by_cases h : i = j ∧ a = b
  · obtain ⟨rfl, rfl⟩ := h
    simp [Register.invariantMatrix, Register.registerMatrix]
  · simp [Register.registerMatrix, h]

omit [DecidableEq K] in
/-- The residual after keeping the repeated diagonal blocks is orthogonal
to the register subspace. -/
theorem average_register_residual_orthogonal (P : Mat) (D F B : I → I → Matrix K K ℝ)
    (hT : average ρ P = Register.invariantMatrix D F) :
    frobeniusPair (P - Register.registerMatrix D) (Register.registerMatrix B) = 0 := by
  rw [frobeniusPair_sub_left, ← average_frobeniusPair ρ P _
    (fun g => permute_registerMatrix ρ g B), hT, ← frobeniusPair_sub_left]
  exact invariant_register_residual_orthogonal D F B

end

end Capacity.Twirl
