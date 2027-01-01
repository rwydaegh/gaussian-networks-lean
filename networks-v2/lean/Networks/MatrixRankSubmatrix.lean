import Networks.MatrixRankRows
import Networks.MatrixTransportGram

/-! Norms of entries in the rectangular and square rank rows. -/

noncomputable section

namespace Networks.MatrixRank

open Matrix
open scoped Matrix

section OperatorNorm

open scoped Matrix.Norms.L2Operator

variable {m n i j : Type*} [Fintype m] [Fintype n] [Fintype i] [Fintype j]
variable [DecidableEq m] [DecidableEq n] [DecidableEq i] [DecidableEq j]

private theorem embedding_matrix_norm_le (f : i → m) (hf : Function.Injective f) :
    ‖(1 : Matrix m m ℝ).submatrix id f‖ ≤ 1 := by
  let E := (1 : Matrix m m ℝ).submatrix id f
  have hE : Eᴴ * E = (1 : Matrix i i ℝ) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    change ((1 : Matrix m m ℝ).submatrix id f)ᵀ * (1 : Matrix m m ℝ).submatrix id f = 1
    rw [transpose_submatrix, transpose_one]
    have he := Matrix.submatrix_mul_equiv (1 : Matrix m m ℝ) 1 f (Equiv.refl m) f
    change (1 : Matrix m m ℝ).submatrix f id * (1 : Matrix m m ℝ).submatrix id f = _ at he
    rw [he, Matrix.one_mul, Matrix.submatrix_one f hf]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self E
  rw [hE] at h
  have hI : ‖(1 : Matrix i i ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
  change ‖E‖ ≤ 1
  nlinarith only [h, hI, norm_nonneg E]

/-- Restricting the rows and columns to subsets cannot increase the operator norm. -/
theorem opNorm_submatrix_le (A : Matrix m n ℝ) (f : i → m) (g : j → n)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    MatrixTransport.opNorm (A.submatrix f g) ≤ MatrixTransport.opNorm A := by
  let F := (1 : Matrix m m ℝ).submatrix id f
  let G := (1 : Matrix n n ℝ).submatrix id g
  have hA : A.submatrix f g = Fᴴ * A * G := by
    have hl := Matrix.one_submatrix_mul f (Equiv.refl m) A
    have hr := Matrix.mul_submatrix_one (Equiv.refl n) g (A.submatrix f id)
    change (1 : Matrix m m ℝ).submatrix f id * A = A.submatrix f id at hl
    change A.submatrix f id * G = A.submatrix f g at hr
    rw [conjTranspose_eq_transpose_of_trivial]
    change _ = ((1 : Matrix m m ℝ).submatrix id f)ᵀ * A * G
    rw [transpose_submatrix, transpose_one, hl, hr]
  change ‖A.submatrix f g‖ ≤ ‖A‖
  rw [hA]
  have hF : ‖Fᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact embedding_matrix_norm_le f hf
  have hG : ‖G‖ ≤ 1 := embedding_matrix_norm_le g hg
  have hFA : ‖Fᴴ * A‖ ≤ ‖A‖ := (Matrix.l2_opNorm_mul _ _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hF (norm_nonneg A))
  exact (Matrix.l2_opNorm_mul _ _).trans
    (by simpa only [mul_one] using mul_le_mul hFA hG (norm_nonneg _) (norm_nonneg A))

/-- Relabeling the coordinates by equivalences preserves the operator norm. -/
theorem opNorm_submatrix_equiv (A : Matrix m n ℝ) (f : i ≃ m) (g : j ≃ n) :
    MatrixTransport.opNorm (A.submatrix f g) = MatrixTransport.opNorm A := by
  refine le_antisymm (opNorm_submatrix_le A f g f.injective g.injective) ?_
  have h := opNorm_submatrix_le (A.submatrix f g) f.symm g.symm f.symm.injective g.symm.injective
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h

end OperatorNorm

theorem blockIndex_injective {N : ℕ} (s : Fin 2) : Function.Injective (blockIndex (N := N) s) := by
  by_cases hs : s = 0 <;> simp [blockIndex, hs, Function.Injective]

/-- Every square block of a contractive two-by-two matrix is contractive. -/
theorem blockAt_contraction {N : ℕ} (A : DoubleMat N) (s t : Fin 2)
    (hA : MatrixTransport.opNorm A ≤ 1) : MatrixClock.Contraction (blockAt A s t) :=
  (opNorm_submatrix_le A _ _ (blockIndex_injective s) (blockIndex_injective t)).trans hA

/-- Every block of a contractive row with two columns is contractive. -/
theorem rowBlock_contraction {N : ℕ} (A : Matrix (Fin N) (Fin N ⊕ Fin N) ℝ) (s : Fin 2)
    (hA : MatrixTransport.opNorm A ≤ 1) : MatrixClock.Contraction (A.submatrix id (blockIndex s)) :=
  (opNorm_submatrix_le A _ _ Function.injective_id (blockIndex_injective s)).trans hA

open scoped Matrix.Norms.Frobenius

/-- Relabeling coordinates also preserves the unnormalized Frobenius norm. -/
theorem frobenius_submatrix_equiv {m n i j : Type*} [Fintype m] [Fintype n] [Fintype i] [Fintype j]
    (A : Matrix m n ℝ) (f : i ≃ m) (g : j ≃ n) : ‖A.submatrix f g‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Gram.frobenius_sq_eq_trace, Gram.frobenius_sq_eq_trace, conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ _ f _]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact g.sum_comp (fun a : n => (Aᴴ * A) a a)

end Networks.MatrixRank
