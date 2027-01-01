import Networks.DoveOrthogonal
import Networks.DoveQuotient

/-! Restore exact pointwise orthogonality and involutions in the uniform-error quotient. -/

namespace Networks.Dove

open scoped Matrix

noncomputable section

variable {I : Type} {n : I → ℕ}

open scoped Matrix.Norms.L2Operator in
/-- A pointwise orthogonal family has a uniform operator bound of one. -/
def stretchFamily (n : I → ℕ) (X : MatrixFamily n) (h : ∀ i, IsOrthogonal (X i)) :
    BoundedFamily n :=
  boundedMk X ⟨1, zero_le_one, fun i => by
    rw [opNorm, Matrix.l2_opNorm_toEuclideanCLM]
    exact (isContraction_iff_norm_le_one (X i)).mp (h i).isContraction⟩

@[simp]
theorem stretchFamily_atIndex (X : MatrixFamily n) (h : ∀ i, IsOrthogonal (X i)) (i : I) :
    (stretchFamily n X h).atIndex i = X i := rfl

open scoped Matrix.Norms.Frobenius

private theorem frobenius_norm_le_of_sqNorm_le {d : ℕ} {A B : SquareMatrix d}
    (h : Capacity.Edge.sqNorm A ≤ Capacity.Edge.sqNorm B) :
    ‖A‖ ≤ ‖B‖ := by
  apply (sq_le_sq₀ (norm_nonneg A) (norm_nonneg B)).mp
  simp only [frobenius_norm_sq_eq_dim_mul_sqNorm]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

variable (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)

/-- An orthogonal error class has orthogonal representatives, and an involution class
admits representatives that are involutions at every index. -/
theorem restore_orthogonal (U : ErrorQuotient n ε hε) (hU : star U * U = 1) (p : Prop)
    (hp : p → U * U = 1) :
    ∃ X : BoundedFamily n, quotientMap ε hε X = U ∧
      (∀ i, IsOrthogonal (X.atIndex i)) ∧ (p → ∀ i, X.atIndex i * X.atIndex i = 1) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : BoundedFamily n, quotientMap ε hε A = U :=
    (errorCon n ε).mk'_surjective U
  have hGram : quotientMap ε hε (star A * A) = quotientMap ε hε 1 := by
    rw [map_mul, map_star, hA, hU, map_one]
  obtain ⟨C, hC, hGramBound⟩ := (quotientMap_eq_iff ε hε _ _).mp hGram
  choose V hV hround using fun i => exists_orthogonal_rounding (A.atIndex i)
  let Y := stretchFamily n V hV
  have hY : quotientMap ε hε Y = U := by
    rw [← hA]
    apply (quotientMap_eq_iff ε hε Y A).mpr
    refine ⟨C, hC, fun i => ?_⟩
    change ‖V i - A.atIndex i‖ ≤ C * ε i
    rw [norm_sub_rev]
    have hi := hGramBound i
    change ‖star (A.atIndex i) * A.atIndex i - 1‖ ≤ C * ε i at hi
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hi
    exact (frobenius_norm_le_of_sqNorm_le (hround i)).trans hi
  by_cases h : p
  · have hSq : quotientMap ε hε (Y * Y) = quotientMap ε hε 1 := by
      rw [map_mul, hY, hp h, map_one]
    obtain ⟨D, hD, hSqBound⟩ := (quotientMap_eq_iff ε hε _ _).mp hSq
    choose W hW hWsq hWround using fun i => exists_involution_rounding (hV i)
    let X := stretchFamily n W hW
    have hXY : quotientMap ε hε X = quotientMap ε hε Y := by
      apply (quotientMap_eq_iff ε hε X Y).mpr
      refine ⟨D, hD, fun i => ?_⟩
      change ‖W i - V i‖ ≤ D * ε i
      rw [norm_sub_rev]
      have hi := hSqBound i
      change ‖V i * V i - 1‖ ≤ D * ε i at hi
      exact (frobenius_norm_le_of_sqNorm_le (hWround i)).trans hi
    exact ⟨X, hXY.trans hY, hW, fun _ => hWsq⟩
  · exact ⟨Y, hY, hV, fun hp' => (h hp').elim⟩

end

end Networks.Dove
