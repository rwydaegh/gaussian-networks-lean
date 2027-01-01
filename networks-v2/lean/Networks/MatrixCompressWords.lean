import Networks.DoveSyntax
import Networks.MatrixClockSpectral
import Mathlib.Tactic.NoncommRing

/-! Quantitative substitution of contraction letters in Dove expressions. -/

noncomputable section

namespace Networks.MatrixCompress

open Matrix MatrixClock
open scoped Matrix
variable {N : ℕ} {V : Type}

/-- Evaluate over a corner by using its projection in each scalar term. -/
def evalWithUnit (P : Mat N) (A : V → Mat N) : Dove.Expr V → Mat N
  | .var i => A i
  | .const q => (q : ℝ) • P
  | .add p q => evalWithUnit P A p + evalWithUnit P A q
  | .mul p q => evalWithUnit P A p * evalWithUnit P A q
  | .adj p => (evalWithUnit P A p)ᵀ

/-- An upper bound for the sum of absolute coefficients after expanding an expression. -/
def mass : Dove.Expr V → ℝ
  | .var _ => 1
  | .const q => |(q : ℝ)|
  | .add p q => mass p + mass q
  | .mul p q => mass p * mass q
  | .adj p => mass p

/-- Coefficient-weighted number of letter occurrences after expansion. -/
def size : Dove.Expr V → ℝ
  | .var _ => 1
  | .const _ => 0
  | .add p q => size p + size q
  | .mul p q => size p * mass q + mass p * size q
  | .adj p => size p

theorem mass_nonneg (e : Dove.Expr V) : 0 ≤ mass e := by
  induction e <;> simp only [mass] <;> positivity

theorem size_nonneg (e : Dove.Expr V) : 0 ≤ size e := by
  induction e with
  | var i => exact zero_le_one
  | const q => exact le_rfl
  | add p q hp hq => exact add_nonneg hp hq
  | mul p q hp hq =>
      exact add_nonneg (mul_nonneg hp (mass_nonneg q)) (mul_nonneg (mass_nonneg p) hq)
  | adj e he => exact he

@[simp] theorem evalWithUnit_one (A : V → Mat N) (e : Dove.Expr V) :
    evalWithUnit 1 A e = e.eval A := by
  induction e <;> simp_all only [evalWithUnit, Dove.Expr.eval]

section OperatorNorm

open scoped Matrix.Norms.L2Operator

theorem opNorm_eval_le (P : Mat N) (A : V → Mat N) (hP : Contraction P)
    (hA : ∀ i, Contraction (A i)) (e : Dove.Expr V) :
    opNorm (evalWithUnit P A e) ≤ mass e := by
  induction e with
  | var i => exact hA i
  | const q =>
      change ‖(q : ℝ) • P‖ ≤ |(q : ℝ)|
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hP
  | add p q hp hq =>
      change ‖evalWithUnit P A p + evalWithUnit P A q‖ ≤ mass p + mass q
      exact (norm_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
      exact (opNorm_mul _ _).trans (mul_le_mul hp hq (opNorm_nonneg _) (mass_nonneg _))
  | adj e he =>
      change opNorm (evalWithUnit P A e)ᵀ ≤ mass e
      rwa [opNorm_transpose]

end OperatorNorm

open scoped Matrix.Norms.Frobenius

private theorem eval_supported (P : Mat N) (B : V → Mat N)
    (hP : Capacity.Edge.IsProjection P)
    (hPB : ∀ i, P * B i = B i) (hBP : ∀ i, B i * P = B i) (e : Dove.Expr V) :
    P * evalWithUnit P B e = evalWithUnit P B e ∧
      evalWithUnit P B e * P = evalWithUnit P B e := by
  induction e with
  | var i => exact ⟨hPB i, hBP i⟩
  | const q => simp [evalWithUnit, hP.2]
  | add p q hp hq => simp [evalWithUnit, Matrix.mul_add, Matrix.add_mul, hp.1, hp.2, hq.1, hq.2]
  | mul p q hp hq =>
      simp only [evalWithUnit]
      exact ⟨by rw [← Matrix.mul_assoc, hp.1], by rw [Matrix.mul_assoc, hq.2]⟩
  | adj e he =>
      simp only [evalWithUnit]
      exact ⟨by simpa only [transpose_mul, hP.1] using congrArg Matrix.transpose he.2,
        by simpa only [transpose_mul, hP.1] using congrArg Matrix.transpose he.1⟩

private theorem one_sided_letter (P A B : Mat N) (hP : Capacity.Edge.IsProjection P) :
    ‖P * A - B‖ ≤ ‖P * A - A * P‖ + ‖P * A * P - B‖ ∧
      ‖A * P - B‖ ≤ ‖P * A - A * P‖ + ‖P * A * P - B‖ := by
  have hp := projection_letter_leakage hP A
  have hl : P * A - P * A * P = P * A * (1 - P) := by rw [mul_sub, mul_one]
  have hr : A * P - P * A * P = (1 - P) * A * P := by
    rw [sub_mul, one_mul, sub_mul]
  constructor
  · calc
      ‖P * A - B‖ ≤ ‖P * A - P * A * P‖ + ‖P * A * P - B‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [hl]; exact add_le_add hp.2 le_rfl
  · calc
      ‖A * P - B‖ ≤ ‖A * P - P * A * P‖ + ‖P * A * P - B‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [hr]; exact add_le_add hp.1 le_rfl

/-- Product substitution in both orientations. Keeping both estimates lets
the adjoint constructor reverse the factors without a new error. -/
theorem one_sided_eval_error_le (P : Mat N) (A B : V → Mat N) (ε : ℝ)
    (hP : Capacity.Edge.IsProjection P)
    (hA : ∀ i, Contraction (A i)) (hB : ∀ i, Contraction (B i))
    (hPB : ∀ i, P * B i = B i) (hBP : ∀ i, B i * P = B i)
    (herr : ∀ i, ‖P * A i - A i * P‖ + ‖P * A i * P - B i‖ ≤ ε)
    (e : Dove.Expr V) :
    ‖P * e.eval A - evalWithUnit P B e‖ ≤ size e * ε ∧
      ‖e.eval A * P - evalWithUnit P B e‖ ≤ size e * ε := by
  induction e with
  | var i =>
      simpa only [Dove.Expr.eval, evalWithUnit, size, one_mul] using
        And.intro ((one_sided_letter P (A i) (B i) hP).1.trans (herr i))
          ((one_sided_letter P (A i) (B i) hP).2.trans (herr i))
  | const q =>
      simp [Dove.Expr.eval, evalWithUnit, size]
  | add p q hp hq =>
      simp only [Dove.Expr.eval, evalWithUnit, size, Matrix.mul_add, add_mul]
      constructor
      · rw [show P * p.eval A + P * q.eval A - (evalWithUnit P B p + evalWithUnit P B q) =
            (P * p.eval A - evalWithUnit P B p) + (P * q.eval A - evalWithUnit P B q) by abel]
        exact (norm_add_le _ _).trans (add_le_add hp.1 hq.1)
      · rw [show p.eval A * P + q.eval A * P - (evalWithUnit P B p + evalWithUnit P B q) =
            (p.eval A * P - evalWithUnit P B p) + (q.eval A * P - evalWithUnit P B q) by abel]
        exact (norm_add_le _ _).trans (add_le_add hp.2 hq.2)
  | mul p q hp hq =>
      let X := p.eval A
      let Y := q.eval A
      let X' := evalWithUnit P B p
      let Y' := evalWithUnit P B q
      have hX'P : X' * P = X' := (eval_supported P B hP hPB hBP p).2
      have hPY' : P * Y' = Y' := (eval_supported P B hP hPB hBP q).1
      have hc := contraction_projection hP
      have hX : opNorm X ≤ mass p := by
        simpa only [X, evalWithUnit_one] using (opNorm_eval_le 1 A contraction_one hA p)
      have hY : opNorm Y ≤ mass q := by
        simpa only [Y, evalWithUnit_one] using (opNorm_eval_le 1 A contraction_one hA q)
      have hX' : opNorm X' ≤ mass p := opNorm_eval_le P B hc hB p
      have hY' : opNorm Y' ≤ mass q := opNorm_eval_le P B hc hB q
      change ‖P * (X * Y) - X' * Y'‖ ≤ (size p * mass q + mass p * size q) * ε ∧
        ‖(X * Y) * P - X' * Y'‖ ≤ (size p * mass q + mass p * size q) * ε
      constructor
      · have heq : P * (X * Y) - X' * Y' = (P * X - X') * Y + X' * (P * Y - Y') := by
          simp only [sub_mul, mul_sub, ← Matrix.mul_assoc, hX'P]
          abel
        rw [heq]
        calc
          _ ≤ ‖(P * X - X') * Y‖ + ‖X' * (P * Y - Y')‖ := norm_add_le _ _
          _ ≤ ‖P * X - X'‖ * opNorm Y + opNorm X' * ‖P * Y - Y'‖ :=
            add_le_add (frobenius_mul_right _ _) (frobenius_mul_left _ _)
          _ ≤ (size p * ε) * mass q + mass p * (size q * ε) :=
            add_le_add (mul_le_mul hp.1 hY (opNorm_nonneg _) ((norm_nonneg (P * X - X')).trans hp.1))
              (mul_le_mul hX' hq.1 (norm_nonneg _) (mass_nonneg p))
          _ = _ := by ring
      · have heq : (X * Y) * P - X' * Y' = X * (Y * P - Y') + (X * P - X') * Y' := by
          simp only [sub_mul, mul_sub, Matrix.mul_assoc, hPY']
          abel
        rw [heq]
        calc
          _ ≤ ‖X * (Y * P - Y')‖ + ‖(X * P - X') * Y'‖ := norm_add_le _ _
          _ ≤ opNorm X * ‖Y * P - Y'‖ + ‖X * P - X'‖ * opNorm Y' :=
            add_le_add (frobenius_mul_left _ _) (frobenius_mul_right _ _)
          _ ≤ mass p * (size q * ε) + (size p * ε) * mass q :=
            add_le_add (mul_le_mul hX hq.2 (norm_nonneg _) (mass_nonneg p))
              (mul_le_mul hp.2 hY' (opNorm_nonneg _) ((norm_nonneg (X * P - X')).trans hp.2))
          _ = _ := by ring
  | adj e he =>
      simp only [size, Dove.Expr.eval, evalWithUnit]
      constructor
      · simpa only [transpose_sub, transpose_mul, hP.1, frobenius_norm_transpose] using
          (show ‖(e.eval A * P - evalWithUnit P B e)ᵀ‖ ≤ size e * ε from by
            rw [frobenius_norm_transpose]
            exact he.2)
      · simpa only [transpose_sub, transpose_mul, hP.1, frobenius_norm_transpose] using
          (show ‖(P * e.eval A - evalWithUnit P B e)ᵀ‖ ≤ size e * ε from by
            rw [frobenius_norm_transpose]
            exact he.1)

/-- The corner residual is bounded by the ambient residual plus one
coefficient-weighted allowance per variable occurrence. -/
theorem residual_le (P : Mat N) (A B : V → Mat N) (ε : ℝ)
    (hP : Capacity.Edge.IsProjection P)
    (hA : ∀ i, Contraction (A i)) (hB : ∀ i, Contraction (B i))
    (hPB : ∀ i, P * B i = B i) (hBP : ∀ i, B i * P = B i)
    (herr : ∀ i, ‖P * A i - A i * P‖ + ‖P * A i * P - B i‖ ≤ ε)
    (e : Dove.Expr V) :
    ‖evalWithUnit P B e‖ ≤ ‖e.eval A‖ + size e * ε := by
  let X := P * e.eval A
  let Y := evalWithUnit P B e
  have hres : ‖X - Y‖ ≤ size e * ε :=
    (one_sided_eval_error_le P A B ε hP hA hB hPB hBP herr e).1
  have heq : Y = X - (X - Y) := by abel
  calc
    ‖Y‖ ≤ ‖X‖ + ‖X - Y‖ := by nth_rw 1 [heq]; exact norm_sub_le _ _
    _ ≤ ‖e.eval A‖ + size e * ε :=
      add_le_add (mul_left_le (contraction_projection hP) _) hres

end Networks.MatrixCompress
