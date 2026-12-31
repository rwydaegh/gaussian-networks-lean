import Networks.DoveWords
import Networks.DoveOrthogonal
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Exact orthogonal generators for doubled finite matrix programs. -/

namespace Networks.Dove

open Matrix
open scoped Matrix

noncomputable section

variable {V J : Type} {n : ℕ}

private abbrev SumMat (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ

private def copyTwice : Mat n →⋆ₐ[ℝ] SumMat n where
  toFun := doubleMatrix
  map_zero' := by simp [doubleMatrix]
  map_one' := fromBlocks_one
  map_add' A B := by simp [doubleMatrix, fromBlocks_add]
  map_mul' A B := by simp [doubleMatrix, fromBlocks_multiply]
  commutes' r := by
    change doubleMatrix (algebraMap ℝ (Mat n) r) = algebraMap ℝ (SumMat n) r
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [← fromBlocks_one, fromBlocks_smul]
    simp [doubleMatrix]
  map_star' A := by
    simp only [doubleMatrix, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_zero]

private def resize : SumMat n →⋆ₐ[ℝ] Mat (n + n) :=
  (Matrix.reindexStarAlgEquiv ℝ ℝ finSumFinEquiv).toStarAlgHom

private def doubleToFin : Mat n →⋆ₐ[ℝ] Mat (n + n) :=
  resize.comp copyTwice

private theorem map_transpose
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix κ κ ℝ) (A : Matrix ι ι ℝ) :
    F Aᵀ = (F A)ᵀ := by
  simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    using map_star F A

private theorem resize_orthogonal {A : SumMat n} (h : IsOrthogonal A) :
    IsOrthogonal (resize A) := by
  have hm := congrArg (resize : SumMat n → Mat (n + n)) (show Aᵀ * A = 1 from h)
  simpa only [IsOrthogonal, map_mul, map_one, map_transpose] using hm

private theorem eval_double (X : V → Mat n) (p : Expr V) :
    p.eval (fun i => doubleToFin (X i)) = doubleToFin (p.eval X) := by
  induction p with
  | var i => rfl
  | const q => simp [Expr.eval, map_smul]
  | add p q hp hq => simp only [Expr.eval, hp, hq, map_add]
  | mul p q hp hq => simp only [Expr.eval, hp, hq, map_mul]
  | adj p hp => simp only [Expr.eval, hp, map_transpose]

private theorem tau_double (hn : 0 < n) (A : Mat n) :
    Capacity.Edge.tau (doubleToFin A) = Capacity.Edge.tau A := by
  simp only [Capacity.Edge.tau, Fintype.card_fin, Nat.cast_add]
  have ht : (doubleToFin A).trace = A.trace + A.trace := by
    let f (i : Fin n ⊕ Fin n) : ℝ := doubleMatrix A i i
    change (∑ i : Fin (n + n), f (finSumFinEquiv.symm i)) = _
    rw [Equiv.sum_comp finSumFinEquiv.symm f, Fintype.sum_sum_type]
    simp only [f, doubleMatrix, fromBlocks_apply₁₁, fromBlocks_apply₂₂, trace, diag_apply]
  rw [ht]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

private def decodePair (k : Kind) (U W : SumMat n) : SumMat n :=
  match k with
  | .proj => (1 / 2 : ℝ) • (1 + U)
  | .contr => (1 / 2 : ℝ) • (U + W)
  | .symm => (1 / 2 : ℝ) • (U + Uᵀ)

private theorem exists_generator_pair (k : Kind) (A : Mat n) (hA : k.Valid A) :
    ∃ U W : SumMat n, IsOrthogonal U ∧ IsOrthogonal W ∧
      (k = .proj → U * U = 1) ∧
      decodePair k U W = doubleMatrix A := by
  cases k with
  | proj =>
    change Capacity.Edge.IsProjection A at hA
    have hc : Capacity.Edge.IsProjection (copyTwice A) := by
      refine ⟨?_, ?_⟩
      · rw [← map_transpose, hA.1]
      · rw [← map_mul, hA.2]
    let U : SumMat n := (2 : ℝ) • copyTwice A - 1
    obtain ⟨hU, hsq, hdecode⟩ := projection_sign hc
    exact ⟨U, 1, hU, by simp [IsOrthogonal], fun _ => hsq, hdecode⟩
  | contr =>
    obtain ⟨U, W, hU, hW, hdecode⟩ :=
      exists_orthogonal_average (show IsContraction A from hA)
    exact ⟨U, W, hU, hW, (fun h => nomatch h), hdecode⟩
  | symm =>
    have h := hA
    change Aᵀ = A ∧ IsContraction A at h
    obtain ⟨U, hU, hdecode⟩ := exists_orthogonal_symmetric_part h.2 h.1
    exact ⟨U, 1, hU, by simp [IsOrthogonal], (fun h => nomatch h), hdecode⟩

namespace System

/-- An exact valid tuple lifts to orthogonal generators on two copies of its coordinate space. -/
theorem exists_exact_orthogonal_lift (S : System V J) (hn : 0 < n) (X : V → Mat n)
    (hX : S.Valid X) (hzero : ∀ j, (S.residual j).eval X = 0) :
    ∃ U : V → Bool → Mat (n + n),
      (∀ i b, (U i b)ᵀ * U i b = 1) ∧
      (∀ i, S.kind i = .proj → U i false * U i false = 1) ∧
      (∀ j, (S.residual j).eval (decode S.kind U) = 0) ∧
      Capacity.Edge.tau (decode S.kind U S.reward) = Capacity.Edge.tau (X S.reward) := by
  choose A B hA hB hsq hread using fun i => exists_generator_pair (S.kind i) (X i) (hX i)
  let U (i : V) (b : Bool) : Mat (n + n) := if b then resize (B i) else resize (A i)
  have hdecode : decode S.kind U = fun i => doubleToFin (X i) := by
    funext i
    have h := congrArg (resize : SumMat n → Mat (n + n)) (hread i)
    cases hk : S.kind i <;> simp only [hk, decode, decodePair, U, Bool.false_eq_true,
      ite_false, ite_true, map_smul, map_add, map_one, map_transpose] at h ⊢ <;> exact h
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro i b
    cases b
    · exact resize_orthogonal (hA i)
    · exact resize_orthogonal (hB i)
  · intro i hi
    have h := congrArg (resize : SumMat n → Mat (n + n)) (hsq i hi)
    simpa only [U, Bool.false_eq_true, ite_false, map_mul, map_one] using h
  · intro j
    rw [hdecode, eval_double, hzero j, map_zero]
  · rw [hdecode, tau_double hn]

/-- Every positive-dimensional exact valid tuple has a positive-dimensional
orthogonal representation preserving the normalized trace of the reward. -/
theorem exists_exact_orthogonal_representation (S : System V J) (hn : 0 < n)
    (X : V → Mat n) (hX : S.Valid X) (hzero : ∀ j, (S.residual j).eval X = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ U : V → Bool → Mat m,
      (∀ i b, (U i b)ᵀ * U i b = 1) ∧
      (∀ i, S.kind i = .proj → U i false * U i false = 1) ∧
      (∀ j, (S.residual j).eval (decode S.kind U) = 0) ∧
      Capacity.Edge.tau (decode S.kind U S.reward) = Capacity.Edge.tau (X S.reward) :=
  ⟨n + n, Nat.add_pos_left hn n, S.exists_exact_orthogonal_lift hn X hX hzero⟩

end System

end

end Networks.Dove
