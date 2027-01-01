import Networks.MatrixGlobalDomain
import Networks.MatrixCompress

/-! From the ambient polynomial clock rows to a rounded spectral clock. -/

noncomputable section

namespace Networks.MatrixGlobal

open Networks.MatrixClock Networks.MatrixProgram Matrix
open scoped Matrix Matrix.Norms.Frobenius

variable {N : ℕ} {Q ι κ : Type}

/-- The original ambient Frobenius defect, before rounding any variables. -/
def error [Fintype Q] [Fintype ι] [Fintype κ] (p : Fixed Q ι κ)
    (types : ι → LetterKind) (period : ℕ) (x : Assignment N Q ι κ) : ℝ :=
  Real.sqrt ((system p types period).defect x)

theorem error_nonneg [Fintype Q] [Fintype ι] [Fintype κ] (p : Fixed Q ι κ)
    (types : ι → LetterKind) (period : ℕ) (x : Assignment N Q ι κ) :
    0 ≤ error p types period x := Real.sqrt_nonneg _

theorem row_le_error [Fintype Q] [Fintype ι] [Fintype κ] (p : Fixed Q ι κ)
    (types : ι → LetterKind) (period : ℕ) (x : Assignment N Q ι κ) (r : Row Q ι κ) :
    ‖(residual p types period r).eval x‖ ≤ error p types period x := by
  unfold error Dove.System.defect
  rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (f := fun i => ‖(residual p types period i).eval x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ r)

/-- Each polar correction is charged in the original, unnormalized Frobenius norm. -/
theorem raw_unitary_rounding (X : Mat N) :
    ∃ U : unitary (Mat N), ‖(U : Mat N) - X‖ ≤ ‖Xᵀ * X - 1‖ :=
  MatrixCompress.exists_unitary_rounding X

private theorem product_change {A B A' B' : Mat N}
    (hA' : Contraction A') (hB : Contraction B) :
    ‖A' * B' - A * B‖ ≤ ‖A' - A‖ + ‖B' - B‖ := by
  rw [show A' * B' - A * B = (A' - A) * B + A' * (B' - B) by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (mul_right_le hB _) (mul_left_le hA' _))

private theorem frobenius_sq_blocks (A B C D : Mat N) :
    ‖fromBlocks A B C D‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + ‖D‖ ^ 2 := by
  have htrace (A B C D : Mat N) : (fromBlocks A B C D).trace = A.trace + D.trace := by
    simp only [trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
  rw [Gram.frobenius_sq_eq_trace, fromBlocks_conjTranspose, fromBlocks_multiply, htrace]
  simp only [trace_add, ← Gram.frobenius_sq_eq_trace]
  ring

/-- Rounded branches and the spectral clock from the actual ambient rows.
All budgets retain the original ambient Frobenius normalization. -/
structure RoundedClock (x : Assignment N Q ι κ) (δ : ℝ) where
  W : Fin 2 → unitary (Mat N)
  branch_close : ∀ s, ‖(W s : Mat N) - x (.branch s)‖ ≤ δ
  branch_shift : ∀ s, let V := clockBranch (x .root) (W s)
    ‖clock.eval x * V - (2 : ℝ) • (V * clock.eval x)‖ ≤ 6 * δ
  levels : SpectralLevels (clockMatrix (x .root) ((x .seed)ᵀ * x .seed))
    (x .root) (clockBranch (x .root) (W 0))
  round_error : ‖clock.eval x - levels.B‖ ≤ 6 * δ
  root_rank : |2 * (levels.E 0).trace - N| ≤ 4 * (6 * δ) ^ 2
  grams : ∀ l,
    let P := levels.E l
    let P' := levels.E (l + 1)
    let M := compressedClockRow levels (clockBranch (x .root) (W 0)) (clockBranch (x .root) (W 1)) l
    let e := levelGramBudget (6 * δ) l
    rowOpNorm M ≤ Real.sqrt 2 ∧
      ‖Mᴴ * M - fromBlocks P' 0 0 P'‖ ≤ e ∧ ‖M * Mᴴ - P‖ ≤ e ∧
      |2 * P'.trace - P.trace| ≤ 4 * e ^ 2

set_option maxHeartbeats 800000 in
/-- Recover both clock branches and their Gram estimates from one finite
Dove residual list. No ambient orthogonality row is assumed exact. -/
theorem exists_rounded_clock [Fintype Q] [Fintype ι] [Fintype κ] (p : Fixed Q ι κ)
    (types : ι → LetterKind) (period : ℕ) (x : Assignment N Q ι κ)
    (hx : (system p types period).Valid x) : Nonempty (RoundedClock x (error p types period x)) := by
  let P := x .root
  let S := (1 : Mat N) - P
  let U := fun s : Fin 2 => x (.branch s)
  let A := clock.eval x
  let V := fun s => U s * S
  let δ := error p types period x
  have hδ : 0 ≤ δ := error_nonneg p types period x
  have hP : Capacity.Edge.IsProjection P := hx .root
  have hS : Contraction S := contraction_complement hP
  have hU (s : Fin 2) : Contraction (U s) := kind_contraction (hx (.branch s))
  have hV (s : Fin 2) : Contraction (V s) := (hU s).mul hS
  have hseed : Contraction (x .seed) := kind_contraction (hx .seed)
  let A₀ := (x .seed)ᵀ * x .seed
  have hA₀ : A₀.IsHermitian := by
    change A₀ᴴ = A₀
    rw [conjTranspose_eq_transpose_of_trivial]
    simp [A₀, transpose_mul]
  have hA₀c : Contraction A₀ := hseed.transpose.mul hseed
  have hAeq : A = clockMatrix P A₀ := eval_clock x
  have hA : Contraction A := hAeq ▸ clock_contraction hP hA₀c
  have hc : ∀ s, ∃ W : unitary (Mat N), ‖(W : Mat N) - U s‖ ≤ δ := by
    intro s
    obtain ⟨W, hW⟩ := raw_unitary_rounding (U s)
    refine ⟨W, hW.trans ?_⟩
    simpa only [residual, eval_exprSub, eval_exprSquare, Dove.Expr.eval, Rat.cast_one, one_smul] using
      row_le_error p types period x (.branchUnitary s)
  choose W hW using hc
  let B := fun s : Fin 2 => clockBranch P (W s)
  have hB (s : Fin 2) : Contraction (B s) := (unitary_contraction (W s)).mul hS
  have hBuf (s : Fin 2) : ‖B s - V s‖ ≤ δ := by
    change ‖(W s : Mat N) * S - U s * S‖ ≤ δ
    rw [← sub_mul]
    exact (mul_right_le hS _).trans (hW s)
  have hsrc (s t : Fin 2) : ‖(B s)ᵀ * B t - (if s = t then S else 0)‖ ≤ 3 * δ := by
    have hraw : ‖(V s)ᵀ * V t - (if s = t then S else 0)‖ ≤ δ := by
      have h := row_le_error p types period x (.branchGram s t)
      by_cases hst : s = t <;>
        simpa [residual, Dove.Expr.eval, hst, V, U, S, P] using h
    have hdiff := product_change (hB s).transpose (hV t) (B' := B t)
      (A := (V s)ᵀ)
    rw [← transpose_sub, frobenius_norm_transpose] at hdiff
    have hsum := (norm_sub_le_norm_sub_add_norm_sub ((B s)ᵀ * B t) ((V s)ᵀ * V t)
      (if s = t then S else 0)).trans (add_le_add hdiff hraw)
    linarith [hBuf s, hBuf t]
  have hrange : ‖B 0 * (B 0)ᵀ + B 1 * (B 1)ᵀ - 1‖ ≤ 6 * δ := by
    have hraw : ‖V 0 * (V 0)ᵀ + V 1 * (V 1)ᵀ - 1‖ ≤ δ := by
      simpa [residual, Dove.Expr.eval, V, U, S, P] using row_le_error p types period x .coverage
    have hd (s : Fin 2) : ‖B s * (B s)ᵀ - V s * (V s)ᵀ‖ ≤ 2 * δ := by
      have h := product_change (hB s) (hV s).transpose (B' := (B s)ᵀ) (A := V s)
      rw [← transpose_sub, frobenius_norm_transpose] at h
      linarith [hBuf s]
    have he : B 0 * (B 0)ᵀ + B 1 * (B 1)ᵀ - 1 =
        (V 0 * (V 0)ᵀ + V 1 * (V 1)ᵀ - 1) +
          ((B 0 * (B 0)ᵀ - V 0 * (V 0)ᵀ) + (B 1 * (B 1)ᵀ - V 1 * (V 1)ᵀ)) := by abel
    rw [he]
    have h := (norm_add_le _ _).trans (add_le_add hraw ((norm_add_le _ _).trans (add_le_add (hd 0) (hd 1))))
    linarith
  have hshift (s : Fin 2) : ‖A * B s - (2 : ℝ) • (B s * A)‖ ≤ 6 * δ := by
    have hraw : ‖A * V s - (2 : ℝ) • (V s * A)‖ ≤ δ := by
      simpa [residual, Dove.Expr.eval, V, U, S, P, A] using row_le_error p types period x (.shift s)
    have he : A * B s - (2 : ℝ) • (B s * A) = (A * V s - (2 : ℝ) • (V s * A)) +
        (A * (B s - V s) - (2 : ℝ) • ((B s - V s) * A)) := by
      simp only [mul_sub, sub_mul, smul_sub]
      abel
    have hd : ‖A * (B s - V s) - (2 : ℝ) • ((B s - V s) * A)‖ ≤ δ + 2 * δ := by
      apply (norm_sub_le _ _).trans (add_le_add ((mul_left_le hA _).trans (hBuf s)) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left ((mul_right_le hA _).trans (hBuf s)) (by norm_num)
    rw [he]
    have h := (norm_add_le _ _).trans (add_le_add hraw hd)
    linarith
  have hgram : ‖(clockRow P (W 0) (W 1))ᴴ * clockRow P (W 0) (W 1) - fromBlocks S 0 0 S‖ ≤ 6 * δ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have he : (clockRow P (W 0) (W 1))ᴴ * clockRow P (W 0) (W 1) - fromBlocks S 0 0 S =
        fromBlocks ((B 0)ᵀ * B 0 - S) ((B 0)ᵀ * B 1 - 0) ((B 1)ᵀ * B 0 - 0) ((B 1)ᵀ * B 1 - S) := by
      simp only [clockRow, ← show ∀ s, B s = clockBranch P (W s) from fun _ => rfl,
        conjTranspose_eq_transpose_of_trivial]
      ext i j
      cases i <;> cases j <;> rfl
    rw [he, frobenius_sq_blocks]
    have h (s t : Fin 2) := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3 * δ)).mpr (hsrc s t)
    have h00 := h 0 0
    have h01 := h 0 1
    have h10 := h 1 0
    have h11 := h 1 1
    norm_num at h00 h01 h10 h11 ⊢
    nlinarith only [h00, h01, h10, h11]
  have hrowrange : ‖clockRow P (W 0) (W 1) * (clockRow P (W 0) (W 1))ᴴ - 1‖ ≤ 6 * δ := by
    unfold clockRow
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
    simpa only [conjTranspose_eq_transpose_of_trivial] using hrange
  have hs₀ := hshift 0
  have hs₁ := hshift 1
  rw [hAeq] at hs₀ hs₁
  obtain ⟨K, hBerr, hroot, hgrams⟩ := exists_clock_two_branch_levels P A₀ (W 0) (W 1)
    hP hA₀ hA₀c hs₀ hs₁ hgram hrowrange
  refine ⟨⟨W, hW, hshift, K, ?_, hroot, hgrams⟩⟩
  rw [eval_clock]
  exact hBerr

#print axioms exists_rounded_clock

end Networks.MatrixGlobal
