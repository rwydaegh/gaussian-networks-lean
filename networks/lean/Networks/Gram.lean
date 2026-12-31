import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Quadratic trace bounds for families of almost orthogonal matrix columns. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix

namespace Networks.Gram

variable {n m ι : Type*} [Fintype n] [Fintype m] [Fintype ι]

theorem frobenius_sq_eq_trace (X : Matrix m n ℝ) :
    ‖X‖ ^ 2 = (Xᴴ * X).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      star_trivial, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [Finset.sum_comm]
    simp only [pow_two]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _

variable [DecidableEq n] [DecidableEq m] [DecidableEq ι]

private theorem sq_sub_projection (X P : Matrix n n ℝ)
    (hX : Xᴴ = X) (hP : Pᴴ = P) (hPP : P * P = P) (hPX : P * X = X) :
    ‖X - P‖ ^ 2 = (X * X).trace - 2 * X.trace + P.trace := by
  have hXP : X * P = X := by
    simpa only [conjTranspose_mul, hX, hP] using congrArg Matrix.conjTranspose hPX
  rw [frobenius_sq_eq_trace, conjTranspose_sub, hX, hP, sub_mul, mul_sub, mul_sub,
    hXP, hPX, hPP]
  simp only [trace_sub]
  ring

/-- The diagonal projection mass is bounded by the receiving projection mass and the
sum of squared Frobenius errors of the Gram blocks. Source and target sizes may differ. -/
theorem trace_le_add_gram_error (P : Matrix m m ℝ) (B : Matrix n n ℝ)
    (Z : ι → Matrix m n ℝ) (hP : Pᴴ = P) (hPP : P * P = P)
    (hB : Bᴴ = B) (hBB : B * B = B) (hPZ : ∀ i, P * Z i = Z i)
    (hZB : ∀ i, Z i * B = Z i) :
    (Fintype.card ι : ℝ) * B.trace ≤ P.trace +
      ∑ i, ∑ j, ‖(Z i)ᴴ * Z j - (if i = j then B else 0)‖ ^ 2 := by
  let T : Matrix m m ℝ := ∑ i, Z i * (Z i)ᴴ
  have hT : Tᴴ = T := by
    simp only [T, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPT : P * T = T := by
    simp only [T, Finset.mul_sum, ← Matrix.mul_assoc, hPZ]
  have hdiag (i : ι) :
      ‖(Z i)ᴴ * Z i - B‖ ^ 2 =
        (((Z i)ᴴ * Z i) * ((Z i)ᴴ * Z i)).trace -
          2 * ((Z i)ᴴ * Z i).trace + B.trace := by
    have hBZ : B * (Z i)ᴴ = (Z i)ᴴ := by
      simpa only [conjTranspose_mul, hB] using congrArg Matrix.conjTranspose (hZB i)
    exact sq_sub_projection _ _ (by simp only [conjTranspose_mul, conjTranspose_conjTranspose]) hB hBB
      (by rw [← Matrix.mul_assoc, hBZ])
  have hpair (i j : ι) :
      ‖(Z i)ᴴ * Z j - (if i = j then B else 0)‖ ^ 2 =
        ((Z i * (Z i)ᴴ) * (Z j * (Z j)ᴴ)).trace +
          (if i = j then B.trace - 2 * (Z i * (Z i)ᴴ).trace else 0) := by
    have hbase :
        (((Z i)ᴴ * Z j)ᴴ * ((Z i)ᴴ * Z j)).trace =
          ((Z i * (Z i)ᴴ) * (Z j * (Z j)ᴴ)).trace := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [trace_mul_comm ((Z j)ᴴ)]
      simp only [Matrix.mul_assoc]
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      rw [hdiag, trace_mul_comm (Z i)]
      have hh := hbase
      rw [show ((Z i)ᴴ * Z i)ᴴ = (Z i)ᴴ * Z i by simp only [conjTranspose_mul, conjTranspose_conjTranspose]] at hh
      rw [hh]
      ring
    · simp only [ite_eq_right hij, sub_zero, frobenius_sq_eq_trace, hbase, add_zero]
  have hsum : (∑ i, ∑ j, ‖(Z i)ᴴ * Z j - (if i = j then B else 0)‖ ^ 2) =
      (T * T).trace + ((Fintype.card ι : ℝ) * B.trace - 2 * T.trace) := by
    simp only [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    · simp only [T, Finset.sum_mul, Finset.mul_sum, trace_sum]
      exact Finset.sum_comm
    · simp only [T, trace_sum, Finset.mul_sum]
  have hnonneg : 0 ≤ ‖T - P‖ ^ 2 := sq_nonneg _
  rw [sq_sub_projection T P hT hP hPP hPT] at hnonneg
  rw [hsum]
  linarith

/-- A left contraction for the Frobenius norm, expressed via the positive
semidefinite certificate I - Aᴴ * A. -/
theorem frobenius_mul_left_le (A X : Matrix n n ℝ)
    (hA : (1 - Aᴴ * A).PosSemidef) : ‖A * X‖ ≤ ‖X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := (hA.conjTranspose_mul_mul_same X).trace_nonneg
  simp only [mul_sub, sub_mul, mul_one, trace_sub, mul_assoc] at h
  simp only [frobenius_sq_eq_trace, conjTranspose_mul, mul_assoc]
  linarith

private theorem projection_complement_psd (B : Matrix n n ℝ)
    (hB : Bᴴ = B) (hBB : B * B = B) : (1 - Bᴴ * B).PosSemidef := by
  have hform : (1 - B)ᴴ * (1 - B) = 1 - Bᴴ * B := by
    simp only [conjTranspose_sub, conjTranspose_one, hB, hBB]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hBB]
    abel
  rw [← hform]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem shift_gram_error (P B J : Matrix n n ℝ)
    (hB : Bᴴ = B) (hBB : B * B = B) (hPB : P * B = B) (hPJ : P * J = J)
    (hJ : (1 - J * Jᴴ).PosSemidef) (i k : ℕ) :
    ‖(J ^ i * B)ᴴ * (J ^ (i + k) * B) - B * J ^ k * B‖ ≤
      (i : ℝ) * ‖Jᴴ * J - P‖ := by
  let Z : ℕ → Matrix n n ℝ := fun i => J ^ i * B
  have hZ0 : Z 0 = B := by simp [Z]
  have hZs (i : ℕ) : Z (i + 1) = J * Z i := by
    simp only [Z, pow_succ', mul_assoc]
  have hPZ (i : ℕ) : P * Z i = Z i := by
    cases i with
    | zero => rw [hZ0, hPB]
    | succ i => rw [hZs, ← mul_assoc, hPJ]
  have hZstar (i : ℕ) (X : Matrix n n ℝ) : ‖(Z i)ᴴ * X‖ ≤ ‖X‖ := by
    induction i generalizing X with
    | zero =>
      rw [hZ0, hB]
      exact frobenius_mul_left_le B X (projection_complement_psd B hB hBB)
    | succ i hi =>
      rw [hZs, conjTranspose_mul, mul_assoc]
      refine (hi (Jᴴ * X)).trans (frobenius_mul_left_le Jᴴ X ?_)
      simpa only [conjTranspose_conjTranspose] using hJ
  have hZright (i : ℕ) (X : Matrix n n ℝ) : ‖X * Z i‖ ≤ ‖X‖ := by
    rw [← frobenius_norm_conjTranspose (X * Z i), conjTranspose_mul,
      ← frobenius_norm_conjTranspose X]
    exact hZstar i Xᴴ
  change ‖(Z i)ᴴ * Z (i + k) - B * J ^ k * B‖ ≤ _
  induction i with
  | zero =>
    rw [hZ0, hB, Nat.zero_add]
    simp only [Z, mul_assoc, sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ i hi =>
    have hsplit :
        (Z (i + 1))ᴴ * Z (i + 1 + k) - B * J ^ k * B =
          ((Z i)ᴴ * Z (i + k) - B * J ^ k * B) +
            (Z i)ᴴ * (Jᴴ * J - P) * Z (i + k) := by
      rw [show i + 1 + k = (i + k) + 1 by omega, hZs i, hZs (i + k),
        conjTranspose_mul, mul_sub, sub_mul]
      simp only [mul_assoc, hPZ]
      abel
    rw [hsplit, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add hi
      ((hZright (i + k) _).trans (hZstar i _)))

/-- The packing step for a shift in the corner P, using the defect of the
isometry row and a common bound for the off-diagonal rows. All norms are
unnormalized Frobenius norms. -/
theorem shift_trace_le (M : ℕ) (P B J : Matrix n n ℝ)
    (hP : Pᴴ = P) (hPP : P * P = P) (hB : Bᴴ = B) (hBB : B * B = B)
    (hPB : P * B = B) (hPJ : P * J = J) (hJ : (1 - J * Jᴴ).PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) (hisom : ‖Jᴴ * J - P‖ ≤ a)
    (hoff : ∀ k : ℕ, 0 < k → k < M → ‖B * J ^ k * B‖ ≤ a) :
    (M : ℝ) * B.trace ≤ P.trace + (M : ℝ) ^ 2 * (M + 1 : ℝ) ^ 2 * a ^ 2 := by
  let Z : Fin M → Matrix n n ℝ := fun i => J ^ (i : ℕ) * B
  have hPZ (i : Fin M) : P * Z i = Z i := by
    change P * (J ^ (i : ℕ) * B) = _
    cases h : (i : ℕ) with
    | zero => simp [Z, h, hPB]
    | succ k => simp only [Z, h, pow_succ', ← mul_assoc, hPJ]
  have hZB (i : Fin M) : Z i * B = Z i := by
    simp only [Z, mul_assoc, hBB]
  have hupper (i j : Fin M) (hij : (i : ℕ) ≤ (j : ℕ)) :
      ‖(Z i)ᴴ * Z j - (if i = j then B else 0)‖ ≤ ((M : ℝ) + 1) * a := by
    let k : ℕ := j.val - i.val
    have hs : i.val + k = j.val := Nat.add_sub_of_le hij
    have h := shift_gram_error P B J hB hBB hPB hPJ hJ i.val k
    rw [hs] at h
    change ‖(Z i)ᴴ * Z j - B * J ^ k * B‖ ≤ _ at h
    have hiM : (i.val : ℝ) ≤ M := by exact_mod_cast i.isLt.le
    have herror : ‖(Z i)ᴴ * Z j - B * J ^ k * B‖ ≤ (M : ℝ) * a :=
      h.trans (mul_le_mul hiM hisom (norm_nonneg _) (by positivity))
    have hrow : ‖B * J ^ k * B - (if i = j then B else 0)‖ ≤ a := by
      split_ifs with heq
      · have hk : k = 0 := by simp [k, heq]
        simpa [hk, hBB] using ha
      · have hk : 0 < k := by
          have hne : i.val ≠ j.val := fun e => heq (Fin.ext e)
          dsimp [k]
          omega
        have hkm : k < M := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
        simpa only [sub_zero] using hoff k hk hkm
    calc
      _ = ‖((Z i)ᴴ * Z j - B * J ^ k * B) +
             (B * J ^ k * B - (if i = j then B else 0))‖ := by
              congr 1
              abel
      _ ≤ (M : ℝ) * a + a := (norm_add_le _ _).trans (add_le_add herror hrow)
      _ = ((M : ℝ) + 1) * a := by ring
  have hblock (i j : Fin M) :
      ‖(Z i)ᴴ * Z j - (if i = j then B else 0)‖ ≤ ((M : ℝ) + 1) * a := by
    rcases le_total i.val j.val with h | h
    · exact hupper i j h
    · rw [← frobenius_norm_conjTranspose, conjTranspose_sub, conjTranspose_mul,
        conjTranspose_conjTranspose]
      have hstar : (if i = j then B else 0 : Matrix n n ℝ)ᴴ =
          (if j = i then B else 0) := by
        by_cases hij : i = j
        · subst j
          simp only [ite_true, hB]
        · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), conjTranspose_zero]
      rw [hstar]
      exact hupper j i h
  have hgram := trace_le_add_gram_error P B Z hP hPP hB hBB hPZ hZB
  rw [Fintype.card_fin] at hgram
  refine hgram.trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ _i : Fin M, ∑ _j : Fin M, (((M : ℝ) + 1) * a) ^ 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) ha)).mpr (hblock i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Networks.Gram
