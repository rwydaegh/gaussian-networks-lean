import Networks.DoveQuotient
import Networks.Gram

/-! Quadratic error bounds for finite families of exact quotient relations. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Networks.Dove

variable {I : Type} {n : I → ℕ} (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)

/-- Every error class has an operator-bounded representative. -/
theorem quotientMap_surjective :
    Function.Surjective (quotientMap ε hε (n := n)) :=
  (errorCon n ε).mk'_surjective

/-- Finitely many quotient-zero residuals have a uniform bound on the sum of their
squared Frobenius norms. -/
theorem quotient_zero_sum {J : Type} [Fintype J] (A : J → BoundedFamily n)
    (h : ∀ j, quotientMap ε hε (A j) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (∑ j, ‖(A j).atIndex i‖ ^ 2) ≤ C * (ε i)^2 := by
  have hb (j : J) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖(A j).atIndex i‖ ≤ C * ε i := by
    have hz : quotientMap ε hε (A j) = quotientMap ε hε (0 : BoundedFamily n) := by
      rw [map_zero]
      exact h j
    obtain ⟨C, hC, hbound⟩ := (quotientMap_eq_iff ε hε (A j) 0).mp hz
    refine ⟨C, hC, fun i => ?_⟩
    have hi := hbound i
    change ‖(A j).atIndex i - 0‖ ≤ C * ε i at hi
    simpa only [sub_zero] using hi
  choose c hc hbound using hb
  refine ⟨∑ j, (c j)^2, Finset.sum_nonneg fun _ _ => sq_nonneg _, fun i => ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hc j) (hε i))).mpr (hbound j i)

/-- Orthogonal quotient Gram blocks imply the corresponding trace inequality
up to a uniform quadratic error on representatives. -/
theorem quotient_gram {P B : BoundedFamily n}
    (hp : ∀ i, Capacity.Edge.IsProjection (P.atIndex i))
    (hb : ∀ i, Capacity.Edge.IsProjection (B.atIndex i))
    {k : ℕ} (Z : Fin k → ErrorQuotient n ε hε)
    (hl : ∀ j, quotientMap ε hε P * Z j = Z j)
    (hr : ∀ j, Z j * quotientMap ε hε B = Z j)
    (hg : ∀ j l, star (Z j) * Z l = if j = l then quotientMap ε hε B else 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      (k : ℝ) * (B.atIndex i).trace ≤ (P.atIndex i).trace + C * (ε i)^2 := by
  choose X hX using fun j => quotientMap_surjective ε hε (Z j)
  let W (j : Fin k) : BoundedFamily n := P * X j * B
  have hW (j : Fin k) : quotientMap ε hε (W j) = Z j := by
    change quotientMap ε hε (P * X j * B) = Z j
    rw [map_mul, map_mul, hX, hl, hr]
  let R (p : Fin k × Fin k) : BoundedFamily n :=
    star (W p.1) * W p.2 - (if p.1 = p.2 then B else 0)
  have hR (p : Fin k × Fin k) : quotientMap ε hε (R p) = 0 := by
    change quotientMap ε hε (star (W p.1) * W p.2 - (if p.1 = p.2 then B else 0)) = 0
    rw [map_sub, map_mul, map_star, hW, hW, hg]
    by_cases h : p.1 = p.2
    · simp only [ite_eq_left h, sub_self]
    · simp only [ite_eq_right h, map_zero, sub_self]
  obtain ⟨C, hC, hbound⟩ := quotient_zero_sum ε hε R hR
  refine ⟨C, hC, fun i => ?_⟩
  have hpstar : (P.atIndex i)ᴴ = P.atIndex i := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (hp i).1]
  have hbstar : (B.atIndex i)ᴴ = B.atIndex i := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (hb i).1]
  have hP (j : Fin k) : P.atIndex i * (W j).atIndex i = (W j).atIndex i := by
    change P.atIndex i * (P.atIndex i * (X j).atIndex i * B.atIndex i) =
      P.atIndex i * (X j).atIndex i * B.atIndex i
    rw [← mul_assoc, ← mul_assoc, (hp i).2]
  have hB (j : Fin k) : (W j).atIndex i * B.atIndex i = (W j).atIndex i := by
    change P.atIndex i * (X j).atIndex i * B.atIndex i * B.atIndex i =
      P.atIndex i * (X j).atIndex i * B.atIndex i
    rw [mul_assoc (P.atIndex i * (X j).atIndex i), (hb i).2]
  have ht := Gram.trace_le_add_gram_error (P.atIndex i) (B.atIndex i)
    (fun j => (W j).atIndex i) hpstar (hp i).2 hbstar (hb i).2 hP hB
  rw [Fintype.card_fin] at ht
  have hnorm (j l : Fin k) :
      ‖(R (j, l)).atIndex i‖ =
        ‖((W j).atIndex i)ᴴ * (W l).atIndex i -
          (if j = l then B.atIndex i else 0)‖ := by
    by_cases hjl : j = l
    · simp only [R, ite_eq_left hjl]
      rfl
    · simp only [R, ite_eq_right hjl]
      rfl
  have hsum := hbound i
  rw [Fintype.sum_prod_type] at hsum
  simp only [hnorm] at hsum
  exact ht.trans (add_le_add_right hsum _)

#print axioms quotient_zero_sum
#print axioms quotient_gram

end Networks.Dove
