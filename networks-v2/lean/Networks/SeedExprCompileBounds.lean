import Networks.SeedArith
import Networks.SeedExprCompileCore

/-! Bounds on values, work registers and ticks for expression evaluation. -/

namespace Networks.SeedExprCompile

open Networks.SeedArith (Expr)

variable {ι : Type}

/-- The used length of the work allocator, reusing the tail after each child. -/
@[simp] def scratchCount : Expr ι → ℕ
  | .var _ => 1
  | .lit _ => 0
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b =>
    max (scratchCount a) (scratchCount b) + 6
  | .ifZero c a b => max (scratchCount c) (max (scratchCount a) (scratchCount b)) + 6

/-- A bound on the output when all input values are at most `M`. -/
@[simp] def valueBound : Expr ι → ℕ → ℕ
  | .var _, M => M
  | .lit n, _ => n
  | .add a b, M => valueBound a M + valueBound b M
  | .mul a b, M => valueBound a M * valueBound b M
  | .sub a _, M | .div a _, M | .mod a _, M => valueBound a M
  | .ifZero _ a b, M => valueBound a M + valueBound b M

theorem eval_le_valueBound (e : Expr ι) (v : ι → ℕ) (M : ℕ) (hv : ∀ i, v i ≤ M) :
    e.eval v ≤ valueBound e M := by
  induction e with
  | var i => exact hv i
  | lit n => exact le_rfl
  | add a b ha hb => exact Nat.add_le_add ha hb
  | mul a b ha hb => exact Nat.mul_le_mul ha hb
  | sub a b ha _ => exact (Nat.sub_le _ _).trans ha
  | div a b ha _ => exact (Nat.div_le_self _ _).trans ha
  | mod a b ha _ => exact (Nat.mod_le _ _).trans ha
  | ifZero c a b _ ha hb =>
    simp only [Expr.eval, valueBound]
    split_ifs <;> omega

theorem valueBound_polynomial (e : Expr ι) : PolynomialBound (valueBound e) := by
  induction e with
  | var _ => exact PolynomialBound.identity
  | lit n => exact PolynomialBound.const n
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | sub _ _ ha _ | div _ _ ha _ | mod _ _ ha _ => exact ha
  | ifZero _ _ _ _ ha hb => exact ha.add hb

/-- Primitive arithmetic and clearing its two argument counters. -/
def binaryTicks (A B : ℕ) : ℕ := 30 * (A+B+1)^2 + ((A+1)+(B+1))

/-- Tick bound when the output register starts at zero. -/
@[simp] def evalTicks : Expr ι → ℕ → ℕ
  | .var _, M => 5*M+2
  | .lit n, _ => n
  | .add a b, M | .sub a b, M | .mul a b, M | .div a b, M | .mod a b, M =>
    evalTicks a M + (evalTicks b M + binaryTicks (valueBound a M) (valueBound b M))
  | .ifZero c a b, M => evalTicks c M + (valueBound c M + 1 + (evalTicks a M + evalTicks b M))

/-- Tick bound with an arbitrary initial output register of value at most `M`. -/
def timeBound (e : Expr ι) (M : ℕ) : ℕ := (M+1) + evalTicks e M

private theorem polynomial_binaryTicks {a b : ℕ → ℕ} (ha : PolynomialBound a)
    (hb : PolynomialBound b) : PolynomialBound (fun M => binaryTicks (a M) (b M)) :=
  ((PolynomialBound.const 30).mul ((ha.add hb).add (PolynomialBound.const 1)).sq).add
    ((ha.add (PolynomialBound.const 1)).add (hb.add (PolynomialBound.const 1)))

private theorem evalTicks_polynomial (e : Expr ι) : PolynomialBound (evalTicks e) := by
  induction e with
  | var _ => exact ((PolynomialBound.const 5).mul PolynomialBound.identity).add (PolynomialBound.const 2)
  | lit n => exact PolynomialBound.const n
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb | mod a b ha hb =>
    exact ha.add (hb.add (polynomial_binaryTicks (valueBound_polynomial a) (valueBound_polynomial b)))
  | ifZero c _ _ hc ha hb =>
    exact hc.add (((valueBound_polynomial c).add (PolynomialBound.const 1)).add (ha.add hb))

theorem timeBound_polynomial (e : Expr ι) : PolynomialBound (timeBound e) :=
  (PolynomialBound.identity.add (PolynomialBound.const 1)).add (evalTicks_polynomial e)

end Networks.SeedExprCompile
