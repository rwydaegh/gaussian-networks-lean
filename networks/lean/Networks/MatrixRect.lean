import Networks.Gram

/-! Quadratic comparison of two rectangular Gram targets. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
namespace Networks.MatrixRect

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem compress_le (P X : Matrix n n ℝ) (hp : Pᴴ = P) (h : P * P = P) :
    ‖P * X * P‖ ≤ ‖X‖ := by
  have ps : (1 - Pᴴ * P).PosSemidef := by
    have H := posSemidef_conjTranspose_mul_self (1 - P)
    convert H using 1
    simp only [conjTranspose_sub, conjTranspose_one, hp, sub_mul, mul_sub, one_mul, mul_one, h]
    abel
  rw [← frobenius_norm_conjTranspose, conjTranspose_mul, hp]
  exact (Gram.frobenius_mul_left_le _ _ ps).trans
    ((frobenius_norm_conjTranspose _).le.trans (Gram.frobenius_mul_left_le _ _ ps))

private theorem swap_sq (B : Matrix m n ℝ) :
    ‖Bᴴ * B‖ ^ 2 = ‖B * Bᴴ‖ ^ 2 := by
  simp only [Gram.frobenius_sq_eq_trace, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [trace_mul_comm Bᴴ]
  simp only [Matrix.mul_assoc]

private theorem gram_one (B : Matrix m n ℝ) (P : Matrix n n ℝ) (Q : Matrix m m ℝ)
    (hP : Pᴴ = P) (hp : P * P = P) (hQ : Qᴴ = Q) (hq : Q * Q = Q) :
    P.trace - Q.trace ≤ 2 * (‖Bᴴ * B - P‖^2 + ‖B * Bᴴ - Q‖^2) := by
  let Z := Q * B * P
  have h := Gram.trace_le_add_gram_error Q P (fun _ : Unit => Z) hQ hq hP hp
    (fun _ => by simp only [Z, ← Matrix.mul_assoc, hq])
    (fun _ => by simp only [Z, Matrix.mul_assoc, hp])
  simp only [Fintype.card_unit, Nat.cast_one, one_mul, Finset.univ_unique,
    Finset.sum_singleton, ite_true] at h
  let C := (1 : Matrix m m ℝ) - Q
  have cs : Cᴴ = C := by simp only [C, conjTranspose_sub, conjTranspose_one, hQ]
  have cc : C * C = C := by
    simp only [C, sub_mul, mul_sub, one_mul, mul_one, hq, sub_self, sub_zero]
  have cq : C * Q = 0 := by simp only [C, sub_mul, one_mul, hq, sub_self]
  have hu : ‖Bᴴ * C * B‖ ≤ ‖B * Bᴴ - Q‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have e : Bᴴ * C * B = (C * B)ᴴ * (C * B) := by
      rw [conjTranspose_mul, cs, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ C C, cc]
    have f : C * B * (C * B)ᴴ = C * (B * Bᴴ - Q) * C := by
      rw [conjTranspose_mul, cs, Matrix.mul_sub C (B * Bᴴ) Q, cq, sub_zero]
      simp only [Matrix.mul_assoc]
    rw [e, swap_sq, f]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (compress_le C _ cs cc)
  have he : Zᴴ * Z - P = P * (Bᴴ * B - P - Bᴴ * C * B) * P := by
    have heq : Zᴴ * Z = P * (Bᴴ * Q * B) * P := by
      simp only [Z, conjTranspose_mul, hP, hQ, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q, hq]
    rw [heq]
    simp only [C, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hp]
    abel
  have hle : ‖Zᴴ * Z - P‖ ≤ ‖Bᴴ * B - P‖ + ‖B * Bᴴ - Q‖ := by
    rw [he]
    exact (compress_le P _ hP hp).trans ((norm_sub_le _ _).trans (add_le_add le_rfl hu))
  have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle
  nlinarith only [h, hs, sq_nonneg (‖Bᴴ * B - P‖ - ‖B * Bᴴ - Q‖)]

/-- Equation (clocks-gram), with coefficient two. No operator-norm assumption on B. -/
theorem gram_bound (B : Matrix m n ℝ) (P : Matrix n n ℝ) (Q : Matrix m m ℝ)
    (hP : Pᵀ = P ∧ P * P = P) (hQ : Qᵀ = Q ∧ Q * Q = Q) :
    |P.trace - Q.trace| ≤ 2 * (‖Bᴴ * B - P‖^2 + ‖B * Bᴴ - Q‖^2) := by
  have p : Pᴴ = P := by simpa using hP.1
  have q : Qᴴ = Q := by simpa using hQ.1
  refine abs_sub_le_iff.mpr ⟨gram_one B P Q p hP.2 q hQ.2, ?_⟩
  have h := gram_one Bᴴ Q P q hQ.2 p hP.2
  rw [conjTranspose_conjTranspose, add_comm] at h
  exact h

end Networks.MatrixRect
#print axioms Networks.MatrixRect.gram_bound
