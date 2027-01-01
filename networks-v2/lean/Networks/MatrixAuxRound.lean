import Networks.DoveSyntax
import Networks.MatrixCompressLetters

/-! Rounding the auxiliary types used by the finite Dove residual list. -/

noncomputable section

namespace Networks.MatrixAux

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

/-- Round an auxiliary contraction to its declared type. Variables that
already satisfy their declared type are preserved exactly. -/
theorem round_kind {n : ℕ} (k : Dove.Kind) (X : Dove.Mat n)
    (hx : MatrixClock.Contraction X) (e : ℝ) (he : 0 ≤ e)
    (hstar : k ≠ .contr → ‖X - Xᵀ‖ ≤ e)
    (hidem : k = .proj → ‖X - X * X‖ ≤ e) :
    ∃ Y : Dove.Mat n, k.Valid Y ∧ ‖X - Y‖ ≤ 20 * e ∧ (k.Valid X → Y = X) := by
  classical
  by_cases hv : k.Valid X
  · exact ⟨X, hv, by rw [sub_self, norm_zero]; positivity, fun _ => rfl⟩
  have hc := (MatrixCompress.contraction_iff X).mp hx
  have hct := hc.transpose
  cases k with
  | contr =>
      exact (hv hc).elim
  | proj =>
      have hleft : (1 - Xᴴ * X).PosSemidef := by
        simpa only [Dove.IsContraction, conjTranspose_eq_transpose_of_trivial] using hc
      have hright : (1 - X * Xᴴ).PosSemidef := by
        simpa only [Dove.IsContraction, conjTranspose_eq_transpose_of_trivial,
          transpose_transpose] using hct
      obtain ⟨Y, hy, hd⟩ := MatrixRound.exists_rounding_of_contraction X hleft hright
      refine ⟨Y, hy, ?_, fun h => (hv h).elim⟩
      rw [conjTranspose_eq_transpose_of_trivial] at hd
      rw [norm_sub_rev X Y]
      linarith [hstar (by decide), hidem rfl]
  | symm =>
      let Y := (1 / 2 : ℝ) • (X + Xᵀ)
      have ht : Yᵀ = Y := by
        simp only [Y, transpose_smul, transpose_add, transpose_transpose, add_comm Xᵀ X]
      have hY : Dove.IsContraction Y := Dove.isContraction_average hc hct
      refine ⟨Y, ⟨ht, hY⟩, ?_, fun h => (hv h).elim⟩
      have hdiff : X - Y = (1 / 2 : ℝ) • (X - Xᵀ) := by
        dsimp only [Y]
        module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [hstar (by decide)]

end Networks.MatrixAux

#print axioms Networks.MatrixAux.round_kind
