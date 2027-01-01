import Networks.DoveMagic
import Networks.DoveSyntax
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Simultaneous real magic squares on independent matrix factors. -/

namespace Networks.Dove

/-- An amplification together with commuting magic squares on auxiliary factors. -/
structure MagicBank (k d n : ℕ) where
  amp : Mat d →⋆ₐ[ℚ] Mat n
  tau_amp : ∀ X, Capacity.Edge.tau (amp X) = Capacity.Edge.tau X
  square : Fin k → MagicSquare (Mat n)
  selfAdjoint : ∀ i a b, star ((square i).entry a b) = (square i).entry a b
  cross : ∀ i j, i ≠ j → ∀ a b c e, Commute ((square i).entry a b) ((square j).entry c e)
  commutes : ∀ i a b (X : Mat d), Commute ((square i).entry a b) (amp X)


open Matrix
open scoped Matrix Kronecker

noncomputable section

private abbrev ProductMat (n : ℕ) :=
  Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ

private def leftFactorRaw (n : ℕ) : Mat n →⋆ₐ[ℚ] ProductMat n where
  toFun A := A ⊗ₖ 1
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' A B := add_kronecker A B _
  map_mul' A B := by rw [← mul_kronecker_mul, one_mul]
  commutes' q := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]
  map_star' A := by
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

private def rightFactorRaw (n : ℕ) : Mat 4 →⋆ₐ[ℚ] ProductMat n where
  toFun B := 1 ⊗ₖ B
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_add' A B := kronecker_add _ A B
  map_mul' A B := by rw [← mul_kronecker_mul, one_mul]
  commutes' q := by
    simp only [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]
  map_star' A := by
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

private def tensorReindex (n : ℕ) : ProductMat n →⋆ₐ[ℚ] Mat (n * 4) :=
  (Matrix.reindexStarAlgEquiv ℚ ℝ finProdFinEquiv).toStarAlgHom

private def leftFactor (n : ℕ) : Mat n →⋆ₐ[ℚ] Mat (n * 4) :=
  (tensorReindex n).comp (leftFactorRaw n)

private def rightFactor (n : ℕ) : Mat 4 →⋆ₐ[ℚ] Mat (n * 4) :=
  (tensorReindex n).comp (rightFactorRaw n)

private theorem tensor_commute {n : ℕ} (A : Mat n) (B : Mat 4) :
    Commute (leftFactor n A) (rightFactor n B) := by
  have h : Commute (leftFactorRaw n A) (rightFactorRaw n B) := by
    change (A ⊗ₖ (1 : Mat 4)) * ((1 : Mat n) ⊗ₖ B) =
      ((1 : Mat n) ⊗ₖ B) * (A ⊗ₖ (1 : Mat 4))
    simp only [← mul_kronecker_mul, mul_one, one_mul]
  exact h.map (tensorReindex n)

private theorem leftFactor_tau {n : ℕ} (A : Mat n) :
    Capacity.Edge.tau (leftFactor n A) = Capacity.Edge.tau A := by
  let C : ProductMat n := A ⊗ₖ (1 : Mat 4)
  have ht : (leftFactor n A).trace = C.trace := by
    let f (i : Fin n × Fin 4) := C i i
    change (∑ i : Fin (n * 4), f (finProdFinEquiv.symm i)) = ∑ i, f i
    exact Equiv.sum_comp finProdFinEquiv.symm f
  simp only [Capacity.Edge.tau, ht, C, trace_kronecker, trace_one, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_mul_right _ _ (by norm_num : (4 : ℝ) ≠ 0)

private def enlargedSquare {k d n : ℕ} (B : MagicBank k d n) :
    Fin (k + 1) → MagicSquare (Mat (n * 4)) :=
  Fin.cases (MagicSquare.realLift.map (rightFactor n).toRingHom)
    (fun i => (B.square i).map (leftFactor n).toRingHom)

private def addSquare {k d n : ℕ} (B : MagicBank k d n) : MagicBank (k + 1) d (n * 4) where
  amp := (leftFactor n).comp B.amp
  tau_amp A := (leftFactor_tau (B.amp A)).trans (B.tau_amp A)
  square := enlargedSquare B
  selfAdjoint i a b := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change star (rightFactor n (MagicSquare.realLift.entry a b)) =
        rightFactor n (MagicSquare.realLift.entry a b)
      rw [← map_star, show star (MagicSquare.realLift.entry a b) =
        MagicSquare.realLift.entry a b from MagicSquare.realLift_isHermitian a b]
    · change star (leftFactor n ((B.square j).entry a b)) =
        leftFactor n ((B.square j).entry a b)
      rw [← map_star, B.selfAdjoint j a b]
  cross i j := by
    refine Fin.cases ?_ (fun v => ?_) i
    · refine Fin.cases ?_ (fun w => ?_) j
      · intro h
        exact (h rfl).elim
      · intro _ a b c e
        exact (tensor_commute ((B.square w).entry c e) (MagicSquare.realLift.entry a b)).symm
    · refine Fin.cases ?_ (fun w => ?_) j
      · intro _ a b c e
        exact tensor_commute ((B.square v).entry a b) (MagicSquare.realLift.entry c e)
      · intro h a b c e
        exact (B.cross v w (fun hvw => h (congrArg Fin.succ hvw)) a b c e).map (leftFactor n)
  commutes i a b A := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (tensor_commute (B.amp A) (MagicSquare.realLift.entry a b)).symm
    · exact (B.commutes j a b A).map (leftFactor n)

/-- Tensoring by one real four-dimensional square at each step gives a finite
bank of mutually commuting magic squares that commute with the amplified algebra. -/
theorem exists_magicBank (k d : ℕ) (hd : 0 < d) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (MagicBank k d n) := by
  induction k with
  | zero =>
    exact ⟨d, hd, ⟨{
      amp := StarAlgHom.id ℚ (Mat d)
      tau_amp := fun _ => rfl
      square := fun i => i.elim0
      selfAdjoint := fun i => i.elim0
      cross := fun i => i.elim0
      commutes := fun i => i.elim0 }⟩⟩
  | succ k ih =>
    obtain ⟨n, hn, ⟨B⟩⟩ := ih
    exact ⟨n * 4, Nat.mul_pos hn (by decide), ⟨addSquare B⟩⟩

end

end Networks.Dove
