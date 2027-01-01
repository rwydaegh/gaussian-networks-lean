import Networks.DoveGram

/-! The trace inequality for a quotient column with half the projection Gram block. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Networks.Dove

variable {I : Type} {n : I → ℕ} (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)

/-- A supported quotient column whose doubled Gram block is a projection yields
the same one-column trace bound, with a uniform quadratic error. -/
theorem quotient_half_gram {P B : BoundedFamily n}
    (hp : ∀ i, Capacity.Edge.IsProjection (P.atIndex i))
    (hb : ∀ i, Capacity.Edge.IsProjection (B.atIndex i))
    (Z : ErrorQuotient n ε hε)
    (hl : quotientMap ε hε P * Z = Z)
    (hr : Z * quotientMap ε hε B = Z)
    (hg : 2 • (star Z * Z) = quotientMap ε hε B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      (B.atIndex i).trace ≤ (P.atIndex i).trace + C * (ε i)^2 := by
  obtain ⟨X, hX⟩ := quotientMap_surjective ε hε Z
  let W : BoundedFamily n := P * X * B
  have hW : quotientMap ε hε W = Z := by
    change quotientMap ε hε (P * X * B) = Z
    rw [map_mul, map_mul, hX, hl, hr]
  let R : BoundedFamily n := 2 • (star W * W) - B
  have hR : quotientMap ε hε R = 0 := by
    change quotientMap ε hε (2 • (star W * W) - B) = 0
    rw [map_sub, map_nsmul, map_mul, map_star, hW, hg, sub_self]
  obtain ⟨C, hC, hbound⟩ := quotient_zero_sum ε hε (fun _ : Unit => R) (fun _ => hR)
  refine ⟨C, hC, fun i => ?_⟩
  let Y : SquareMatrix (n i) := Real.sqrt 2 • W.atIndex i
  have hpstar : (P.atIndex i)ᴴ = P.atIndex i := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (hp i).1]
  have hbstar : (B.atIndex i)ᴴ = B.atIndex i := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (hb i).1]
  have hPW : P.atIndex i * W.atIndex i = W.atIndex i := by
    change P.atIndex i * (P.atIndex i * X.atIndex i * B.atIndex i) =
      P.atIndex i * X.atIndex i * B.atIndex i
    rw [← mul_assoc, ← mul_assoc, (hp i).2]
  have hWB : W.atIndex i * B.atIndex i = W.atIndex i := by
    change P.atIndex i * X.atIndex i * B.atIndex i * B.atIndex i =
      P.atIndex i * X.atIndex i * B.atIndex i
    rw [mul_assoc (P.atIndex i * X.atIndex i), (hb i).2]
  have hPY : P.atIndex i * Y = Y := by
    change P.atIndex i * (Real.sqrt 2 • W.atIndex i) = Real.sqrt 2 • W.atIndex i
    rw [mul_smul_comm, hPW]
  have hYB : Y * B.atIndex i = Y := by
    change (Real.sqrt 2 • W.atIndex i) * B.atIndex i = Real.sqrt 2 • W.atIndex i
    rw [smul_mul_assoc, hWB]
  have hscale : Yᴴ * Y - B.atIndex i = R.atIndex i := by
    change (Real.sqrt 2 • W.atIndex i)ᴴ * (Real.sqrt 2 • W.atIndex i) - B.atIndex i =
      (2 : ℕ) • ((W.atIndex i)ᴴ * W.atIndex i) - B.atIndex i
    rw [Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
      Real.mul_self_sqrt (by norm_num)]
    simp only [two_smul]
  have ht := Gram.trace_le_add_gram_error (P.atIndex i) (B.atIndex i)
    (fun _ : Unit => Y) hpstar (hp i).2 hbstar (hb i).2 (fun _ => hPY) (fun _ => hYB)
  rw [Fintype.card_unique, Nat.cast_one, one_mul, Fintype.sum_unique,
    Fintype.sum_unique] at ht
  change (B.atIndex i).trace ≤ (P.atIndex i).trace + ‖Yᴴ * Y - B.atIndex i‖ ^ 2 at ht
  rw [hscale] at ht
  have hi := hbound i
  rw [Fintype.sum_unique] at hi
  exact ht.trans (add_le_add_right hi _)

#print axioms quotient_half_gram

end Networks.Dove
