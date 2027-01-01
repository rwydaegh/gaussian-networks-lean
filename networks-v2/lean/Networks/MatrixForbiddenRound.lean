import Networks.MatrixForbiddenCorner
import Networks.MatrixBlocks

/-! Round packed projections within the common eigenspaces of the printed bits. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
open Matrix Networks.MatrixClock Networks.MatrixRoundWords Networks.MatrixBlocks

namespace Networks.MatrixForbidden

variable {N : ℕ} {ι ω : Type*} [Fintype ω] [DecidableEq ω]

/-- Every diagonal block rounds independently. The total error is bounded
by twice the off-diagonal Frobenius norm. -/
theorem exists_block_rounding (P : Partition ω (Fin N)) (hunit : P.unit = 1)
    (X : Mat N) (hX : Capacity.Edge.IsProjection X) :
    ∃ B : Mat N, Capacity.Edge.IsProjection B ∧
      (∀ u, P.proj u * B = B * P.proj u) ∧ ‖X - B‖ ≤ 2 * ‖X - pinch P P X‖ := by
  classical
  choose A hA hl _ _ herr using fun u : ω =>
    MatrixRound.exists_compression_projection_sq (P.proj u) X (P.isProjection u) hX
  let B : Mat N := ∑ u, A u
  have hleft (u : ω) : P.proj u * B = A u := by
    change P.proj u * (∑ v, A v) = A u
    rw [Matrix.mul_sum, Finset.sum_eq_single u]
    · exact hl u
    · intro v _ hv
      calc
        _ = P.proj u * (P.proj v * A v) := by rw [hl v]
        _ = _ := by rw [← Matrix.mul_assoc, P.orthogonal _ _ hv.symm, Matrix.zero_mul]
    · simp
  have hAt : ∀ u, (A u)ᵀ = A u := fun u => (hA u).1
  have hBt : Bᵀ = B := by simp [B, Matrix.transpose_sum, hAt]
  have hright (u : ω) : B * P.proj u = A u := by
    simpa only [Matrix.transpose_mul, hBt, P.proj_transpose, (hA u).1] using
      congrArg Matrix.transpose (hleft u)
  have hBB : B * B = B := by
    have hh (u : ω) : B * A u = A u := by
      calc
        _ = B * (P.proj u * A u) := by rw [hl u]
        _ = _ := by rw [← Matrix.mul_assoc, hright u, (hA u).2]
    change B * (∑ u, A u) = _
    simp only [Matrix.mul_sum, hh, B]
  refine ⟨B, ⟨hBt, hBB⟩, fun u => (hleft u).trans (hright u).symm, ?_⟩
  let R (u : ω) := P.proj u * X * P.proj u - A u
  have hs : P.unit * X = X := by rw [hunit, Matrix.one_mul]
  have ht : X * P.unit = X := by rw [hunit, Matrix.mul_one]
  have henergy : ‖pinch P P X - B‖ ^ 2 ≤ ‖X - pinch P P X‖ ^ 2 := by
    rw [offdiag_sq_eq_sum_right P P X hs ht, hunit]
    have hsum : pinch P P X - B = ∑ u, R u := by
      simp only [pinch, block, B, R, Finset.sum_sub_distrib]
    rw [hsum, sum_supported_norm_sq P R]
    · exact Finset.sum_le_sum fun u _ => herr u
    · intro u
      simp only [R, Matrix.mul_sub, ← Matrix.mul_assoc, P.proj_idem, hl]
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp henergy
  linarith [norm_sub_le_norm_sub_add_norm_sub X (pinch P P X) B]

/-- Move a printed row from the stored projections to the rounded letters,
retaining the right claim projection. -/
theorem row_error_le (E : Mat N) (hE : Capacity.Edge.IsProjection E)
    (Z A : ι → Mat N) (hZ : ∀ i, Capacity.Edge.IsProjection (Z i))
    (hA : ∀ i, Capacity.Edge.IsProjection (A i))
    {d : ℝ} (hd : ∀ i, ‖Z i - A i‖ ≤ d) (row : List (ℝ × List ι)) :
    ‖polynomialEval 1 A row * E‖ ≤ ‖polynomialEval 1 Z row * E‖ + d * polynomialSize row := by
  have hsub :=
    polynomial_compression_error_le (1 : Mat N) Z A (fun _ => d)
      ⟨transpose_one, one_mul _⟩ (fun i => contraction_projection (hZ i))
      (fun i => contraction_projection (hA i)) (fun _ => mul_one _) (by simpa using hd) row
  rw [Matrix.one_mul, Matrix.mul_one, norm_sub_rev] at hsub
  calc
    _ ≤ ‖polynomialEval 1 Z row * E‖ +
        ‖(polynomialEval 1 A row - polynomialEval 1 Z row) * E‖ := by
      rw [Matrix.sub_mul]
      simpa only [sub_zero, add_comm] using
        norm_sub_le_norm_sub_add_norm_sub (polynomialEval 1 A row * E)
          (polynomialEval 1 Z row * E) (0 : Mat N)
    _ ≤ _ := add_le_add le_rfl ((mul_right_le (contraction_projection hE) _).trans
      (hsub.trans (polynomialError_le_size _ d (fun _ => le_rfl) _)))

/-- Replacing a pin letter by a rounded projection costs at most its
substitution error. -/
theorem pin_error_le (E X Z A : Mat N) (hE : Capacity.Edge.IsProjection E) :
    ‖(A - X) * E‖ ≤ ‖(Z - X) * E‖ + ‖Z - A‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub ((A - X) * E) ((Z - X) * E) (0 : Mat N)
  have he : (A - X) * E - (Z - X) * E = (A - Z) * E := by
    rw [← Matrix.sub_mul]
    congr 1
    abel
  rw [he, sub_zero, sub_zero] at h
  have hn := mul_right_le (contraction_projection hE) (A - Z)
  rw [norm_sub_rev A Z] at hn
  linarith

end Networks.MatrixForbidden
