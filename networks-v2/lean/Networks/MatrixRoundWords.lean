import Networks.MatrixClock
import Networks.MatrixRound

/-! Stability of finite matrix polynomial rows under corner compression and rounding. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open Networks.MatrixClock

namespace Networks.MatrixRoundWords

variable {N : ℕ} {ι : Type*}

/-- Evaluate an ordered word with the given identity for the empty word. -/
def wordEval (unit : Mat N) (A : ι → Mat N) : List ι → Mat N
  | [] => unit
  | i :: w => A i * wordEval unit A w

/-- A finite real linear combination of words. The empty word is allowed. -/
def polynomialEval (unit : Mat N) (A : ι → Mat N) :
    List (ℝ × List ι) → Mat N
  | [] => 0
  | (c, w) :: p => c • wordEval unit A w + polynomialEval unit A p

/-- Add one error allowance per occurrence in a word. -/
def wordError (err : ι → ℝ) (w : List ι) : ℝ := (w.map err).sum

/-- Weight the occurrence errors by the absolute values of the coefficients. -/
def polynomialError (err : ι → ℝ) (p : List (ℝ × List ι)) : ℝ :=
  (p.map fun (c, w) => |c| * wordError err w).sum

/-- The coefficient-weighted number of letter occurrences in a row. -/
def polynomialSize (p : List (ℝ × List ι)) : ℝ :=
  (p.map fun (c, w) => |c| * (w.length : ℝ)).sum

/-- A uniform error per letter bounds the weighted row error by the
coefficient-weighted number of occurrences. -/
theorem polynomialError_le_size (err : ι → ℝ) (ε : ℝ) (herr : ∀ i, err i ≤ ε)
    (p : List (ℝ × List ι)) : polynomialError err p ≤ ε * polynomialSize p := by
  have hw (w : List ι) : wordError err w ≤ ε * (w.length : ℝ) := by
    induction w with
    | nil => simp [wordError]
    | cons i w ih =>
      change err i + wordError err w ≤ ε * ((w.length + 1 : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith [herr i]
  induction p with
  | nil => simp [polynomialError, polynomialSize]
  | cons t p ih =>
    obtain ⟨c, w⟩ := t
    change |c| * wordError err w + polynomialError err p ≤
      ε * (|c| * (w.length : ℝ) + polynomialSize p)
    calc
      _ ≤ |c| * (ε * (w.length : ℝ)) + ε * polynomialSize p :=
        add_le_add (mul_le_mul_of_nonneg_left (hw w) (abs_nonneg c)) ih
      _ = _ := by ring

/-- Interpret the right copy of the variable alphabet as transposed letters. -/
def withTranspose (A : ι → Mat N) : Sum ι ι → Mat N :=
  Sum.elim A fun i => (A i)ᵀ

private theorem contractive_word (A : ι → Mat N) (hA : ∀ i, Contraction (A i))
    (w : List ι) : Contraction (wordEval 1 A w) := by
  induction w with
  | nil => exact contraction_one
  | cons i w ih => exact (hA i).mul ih

private theorem left_corner_cut (P A : Mat N)
    (hP : Capacity.Edge.IsProjection P) :
    (P * A - A * P) * (1 - P) = P * A - P * A * P := by
  have hp : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.2, sub_self]
  have hzero : A * P * (1 - P) = 0 := by rw [Matrix.mul_assoc, hp, mul_zero]
  rw [sub_mul, hzero, sub_zero, mul_sub, mul_one]

private theorem left_corner_cut_norm_le (P A : Mat N)
    (hP : Capacity.Edge.IsProjection P) :
    ‖P * A - P * A * P‖ ≤ ‖P * A - A * P‖ := by
  simpa only [left_corner_cut P A hP] using
    (mul_right_le (contraction_complement hP) (P * A - A * P))

private theorem left_corner_change_le (P A B : Mat N)
    (hP : Capacity.Edge.IsProjection P) :
    ‖P * A - B‖ ≤ ‖P * A - A * P‖ + ‖P * A * P - B‖ := by
  calc
    ‖P * A - B‖ ≤ ‖P * A - P * A * P‖ + ‖P * A * P - B‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (left_corner_cut_norm_le P A hP) le_rfl

/-- Inserting the corner projection and replacing each letter costs at most
the sum of the commutator and replacement errors, counted with multiplicity. -/
theorem word_compression_error_le (P : Mat N) (A B : ι → Mat N) (err : ι → ℝ)
    (hP : Capacity.Edge.IsProjection P) (hA : ∀ i, Contraction (A i))
    (hB : ∀ i, Contraction (B i)) (hBP : ∀ i, B i * P = B i)
    (herr : ∀ i, ‖P * A i - A i * P‖ + ‖P * A i * P - B i‖ ≤ err i)
    (w : List ι) :
    ‖P * wordEval 1 A w * P - wordEval P B w‖ ≤ wordError err w := by
  induction w with
  | nil => simp [wordEval, wordError, hP.2]
  | cons i w ih =>
    let W := wordEval 1 A w
    let V := wordEval P B w
    have hexpand :
        P * (A i * W) * P - B i * V =
          (P * A i - B i) * (W * P) + B i * (P * W * P - V) := by
      simp only [sub_mul, mul_sub, ← Matrix.mul_assoc, hBP i]
      abel
    change ‖P * (A i * W) * P - B i * V‖ ≤ err i + wordError err w
    rw [hexpand]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (mul_right_le ((contractive_word A hA w).mul (contraction_projection hP)) _).trans
        ((left_corner_change_le P (A i) (B i) hP).trans (herr i))
    · exact (mul_left_le (hB i) _).trans ih

/-- The telescoping error bound for a finite polynomial row in contraction
letters. Replacing the ambient identity by the corner identity costs zero. -/
theorem polynomial_compression_error_le (P : Mat N) (A B : ι → Mat N)
    (err : ι → ℝ) (hP : Capacity.Edge.IsProjection P)
    (hA : ∀ i, Contraction (A i)) (hB : ∀ i, Contraction (B i))
    (hBP : ∀ i, B i * P = B i)
    (herr : ∀ i, ‖P * A i - A i * P‖ + ‖P * A i * P - B i‖ ≤ err i)
    (p : List (ℝ × List ι)) :
    ‖P * polynomialEval 1 A p * P - polynomialEval P B p‖ ≤ polynomialError err p := by
  induction p with
  | nil => simp [polynomialEval, polynomialError]
  | cons t p ih =>
    obtain ⟨c, w⟩ := t
    change ‖P * (c • wordEval 1 A w + polynomialEval 1 A p) * P -
      (c • wordEval P B w + polynomialEval P B p)‖ ≤
      |c| * wordError err w + polynomialError err p
    have heq :
        P * (c • wordEval 1 A w + polynomialEval 1 A p) * P -
          (c • wordEval P B w + polynomialEval P B p) =
          c • (P * wordEval 1 A w * P - wordEval P B w) +
            (P * polynomialEval 1 A p * P - polynomialEval P B p) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (word_compression_error_le P A B err hP hA hB hBP herr w)
      (abs_nonneg c)

/-- A polynomial residual in the corner is bounded by the ambient residual
plus the compression and substitution errors. -/
theorem polynomial_residual_le (P : Mat N) (A B : ι → Mat N) (err : ι → ℝ)
    (hP : Capacity.Edge.IsProjection P) (hA : ∀ i, Contraction (A i))
    (hB : ∀ i, Contraction (B i)) (hBP : ∀ i, B i * P = B i)
    (herr : ∀ i, ‖P * A i - A i * P‖ + ‖P * A i * P - B i‖ ≤ err i)
    (p : List (ℝ × List ι)) :
    ‖polynomialEval P B p‖ ≤ ‖polynomialEval 1 A p‖ + polynomialError err p := by
  let X := polynomialEval 1 A p
  let Y := polynomialEval P B p
  have hPc := contraction_projection hP
  have hcorner : ‖P * X * P‖ ≤ ‖X‖ :=
    (mul_right_le hPc _).trans (mul_left_le hPc _)
  have heq : Y = P * X * P - (P * X * P - Y) := by abel
  calc
    ‖Y‖ ≤ ‖P * X * P‖ + ‖P * X * P - Y‖ := by
      nth_rw 1 [heq]
      exact norm_sub_le _ _
    _ ≤ ‖X‖ + polynomialError err p :=
      add_le_add hcorner (polynomial_compression_error_le P A B err hP hA hB hBP herr p)

/-- The row bound applies to transpose polynomials with the same allowance
for a letter and its transpose. Both occurrences use the same replacement. -/
theorem transpose_polynomial_residual_le (P : Mat N) (A B : ι → Mat N) (err : ι → ℝ)
    (hP : Capacity.Edge.IsProjection P) (hA : ∀ i, Contraction (A i))
    (hB : ∀ i, Contraction (B i)) (hPB : ∀ i, P * B i = B i) (hBP : ∀ i, B i * P = B i)
    (herr : ∀ i, ‖P * A i - A i * P‖ + ‖P * A i * P - B i‖ ≤ err i)
    (p : List (ℝ × List (Sum ι ι))) :
    ‖polynomialEval P (withTranspose B) p‖ ≤ ‖polynomialEval 1 (withTranspose A) p‖ +
      polynomialError (Sum.elim err err) p := by
  apply polynomial_residual_le P (withTranspose A) (withTranspose B) _ hP
  · intro j
    cases j with
    | inl i => exact hA i
    | inr i => exact (hA i).transpose
  · intro j
    cases j with
    | inl i => exact hB i
    | inr i => exact (hB i).transpose
  · intro j
    cases j with
    | inl i => exact hBP i
    | inr i =>
      change (B i)ᵀ * P = (B i)ᵀ
      simpa only [transpose_mul, hP.1] using congrArg Matrix.transpose (hPB i)
  · intro j
    cases j with
    | inl i => exact herr i
    | inr i =>
      change ‖P * (A i)ᵀ - (A i)ᵀ * P‖ + ‖P * (A i)ᵀ * P - (B i)ᵀ‖ ≤ err i
      have hcomm : ‖P * (A i)ᵀ - (A i)ᵀ * P‖ = ‖P * A i - A i * P‖ := by
        calc
          _ = ‖(A i)ᵀ * P - P * (A i)ᵀ‖ := norm_sub_rev _ _
          _ = ‖(P * A i - A i * P)ᵀ‖ := by simp only [transpose_sub, transpose_mul, hP.1]
          _ = _ := frobenius_norm_transpose _
      have hsub : ‖P * (A i)ᵀ * P - (B i)ᵀ‖ = ‖P * A i * P - B i‖ := by
        calc
          _ = ‖(P * A i * P - B i)ᵀ‖ := by
            simp only [transpose_sub, transpose_mul, hP.1, Matrix.mul_assoc]
          _ = _ := frobenius_norm_transpose _
      rw [hcomm, hsub]
      exact herr i

private theorem off_corner_le_commutator (P A : Mat N) (hP : Capacity.Edge.IsProjection P) :
    ‖(1 - P) * A * P‖ ≤ ‖P * A - A * P‖ := by
  have hp : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.2, sub_self]
  have heq : (1 - P) * A * P = (1 - P) * (A * P - P * A) := by
    rw [mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ P A, hp, zero_mul, sub_zero]
  rw [heq, norm_sub_rev (P * A) (A * P)]
  exact mul_left_le (contraction_complement hP) _

/-- A single choice of rounded projection letters works for every polynomial
row. The residual bound charges twice the commutator error per occurrence. -/
theorem exists_projected_polynomial_rows (P : Mat N) (A : ι → Mat N)
    (hP : Capacity.Edge.IsProjection P) (hA : ∀ i, Capacity.Edge.IsProjection (A i)) :
    ∃ B : ι → Mat N, (∀ i, Capacity.Edge.IsProjection (B i) ∧ P * B i = B i ∧ B i * P = B i) ∧
      ∀ p : List (ℝ × List ι), ‖polynomialEval P B p‖ ≤
        ‖polynomialEval 1 A p‖ + polynomialError (fun i => 2 * ‖P * A i - A i * P‖) p := by
  classical
  have hex (i : ι) := MatrixRound.exists_compression_projection_sq P (A i) hP (hA i)
  choose B hB hPB hBP htr hs using hex
  refine ⟨B, fun i => ⟨hB i, hPB i, hBP i⟩, fun p => ?_⟩
  apply polynomial_residual_le P A B _ hP (fun i => contraction_projection (hA i))
    (fun i => contraction_projection (hB i)) hBP _ p
  intro i
  have herr := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hs i)
  have hcomm := herr.trans (off_corner_le_commutator P (A i) hP)
  linarith

end Networks.MatrixRoundWords
