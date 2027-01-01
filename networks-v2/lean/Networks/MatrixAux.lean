import Networks.MatrixAuxBase
import Networks.MatrixAuxLip
import Networks.MatrixAuxRound

/-! Quadratic support bounds survive rounding the auxiliary projections.
The distinguished projections remain exact and unchanged. -/

noncomputable section
namespace Networks.MatrixAux
open MatrixClock MatrixGlobal Dove
open scoped Matrix Matrix.Norms.Frobenius
variable {d n : ℕ} {V J : Type} [Fintype V] [Fintype J] (S : MatrixBody.System d V J)

def loss : ℝ := ∑ j, (1 + 20 * MatrixCompress.size (S.residual j)) ^ 2

omit [Fintype V] in
theorem loss_nonneg : 0 ≤ loss S := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem correct {X : V → Dove.Mat n} (hx : (relaxed S).Valid X) :
    ∃ Y : V → Dove.Mat n, S.Valid Y ∧ (∀ j, Y (S.reward j) = X (S.reward j)) ∧
      S.defect Y ≤ loss S * (relaxed S).defect X := by
  let δ := Real.sqrt ((relaxed S).defect X)
  have he : 0 ≤ δ := Real.sqrt_nonneg _
  have hs : δ ^ 2 = (relaxed S).defect X :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hc : ∀ i, Contraction (X i) := fun i => kind_contraction (hx i)
  have hstar (i : V) (h : S.kind i ≠ .contr) : ‖X i - (X i)ᵀ‖ ≤ δ := by
    have hu : ‖(side S i false).eval X‖ ≤ δ := row_le S X (.inr (i,false))
    simpa [side, h, Expr.eval] using hu
  have hidem (i : V) (h : S.kind i = .proj) : ‖X i - X i * X i‖ ≤ δ := by
    have hu : ‖(side S i true).eval X‖ ≤ δ := row_le S X (.inr (i,true))
    simpa [side, h, Expr.eval] using hu
  choose Y hy hxy hfix using fun i => round_kind (S.kind i) (X i) (hc i) δ he (hstar i) (hidem i)
  have hcy : ∀ i, Contraction (Y i) := fun i => kind_contraction (hy i)
  refine ⟨Y,hy,fun j => hfix _ (reward_valid S hx j),?_⟩
  rw [loss, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  let f := S.residual j
  have hr : ‖f.eval X‖ ≤ δ := row_le S X (.inl j)
  have hbound : ‖f.eval Y‖ ≤ (1 + 20 * MatrixCompress.size f) * δ := by
    have hl := lipschitz_with_size f X Y hc hcy _ hxy
    rw [norm_sub_rev] at hl
    calc
      _ = ‖f.eval Y - f.eval X + f.eval X‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := (add_le_add hl hr).trans_eq (by ring)
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (by rw [mul_pow, hs])

theorem relaxed_stable {K : Set (Fin d → ℝ)} (h : S.Stable K) :
    (relaxed S).Stable K := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C * loss S, mul_nonneg hC (loss_nonneg S), ?_⟩
  intro n hn X hx s H hs
  obtain ⟨Y,hy,he,hdef⟩ := correct S hx
  have hu := h n hn Y hy s H hs
  simp_rw [he] at hu
  refine hu.trans (add_le_add_right ?_ _)
  exact (mul_le_mul_of_nonneg_left hdef
    (mul_nonneg hC (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans_eq (by ring)

theorem relaxed_realizes {K : Set (Fin d → ℝ)} (h : S.Realizes K) :
    (relaxed S).Realizes K :=
  ⟨relaxed_stable S h.1, fun p hp => relaxed_approaches S (h.2 p hp)⟩

end Networks.MatrixAux
#print axioms Networks.MatrixAux.relaxed_realizes
