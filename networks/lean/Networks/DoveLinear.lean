import Networks.DoveDecode
import Networks.DoveCorners

/-! Rational affine rows and zero products on a finite family of projection variables. -/

namespace Networks.Dove

/-- An affine expression in named projection variables. -/
inductive Linear (A : Type) where
  | zero
  | one
  | atom (a : A)
  | add (p q : Linear A)
  | sub (p q : Linear A)
  | natMul (m : ℕ) (p : Linear A)
  | scale (q : ℚ) (p : Linear A)

namespace Linear

variable {A V : Type} {R : Type} [Ring R] [Algebra ℚ R]

instance : Zero (Linear A) := ⟨.zero⟩
instance : One (Linear A) := ⟨.one⟩
instance : Add (Linear A) := ⟨.add⟩
instance : Sub (Linear A) := ⟨.sub⟩

/-- Interpret the affine expression in a rational algebra. -/
def eval (X : A → R) : Linear A → R
  | .zero => 0
  | .one => 1
  | .atom a => X a
  | .add p q => eval X p + eval X q
  | .sub p q => eval X p - eval X q
  | .natMul m p => (m : R) * eval X p
  | .scale q p => q • eval X p

@[simp] theorem eval_zero (X : A → R) : eval X 0 = 0 := rfl
@[simp] theorem eval_one (X : A → R) : eval X 1 = 1 := rfl
@[simp] theorem eval_atom (X : A → R) (a : A) : eval X (.atom a) = X a := rfl
@[simp] theorem eval_add (X : A → R) (p q : Linear A) :
    eval X (p + q) = eval X p + eval X q := rfl
@[simp] theorem eval_sub (X : A → R) (p q : Linear A) :
    eval X (p - q) = eval X p - eval X q := rfl
@[simp] theorem eval_natMul (X : A → R) (m : ℕ) (p : Linear A) :
    eval X (.natMul m p) = (m : R) * eval X p := rfl
@[simp] theorem eval_scale (X : A → R) (q : ℚ) (p : Linear A) :
    eval X (.scale q p) = q • eval X p := rfl

/-- Substitute a linear expression for each word in an expanded residual. -/
def row (Y : Word V → Linear A) : Affine V → Linear A
  | [] => 0
  | (q, w) :: a => .scale q (Y w) + row Y a

theorem eval_row (X : A → R) (Y : Word V → Linear A) (a : Affine V) :
    (row Y a).eval X = Affine.algebraEval (fun w => (Y w).eval X) a := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    rcases t with ⟨q, w⟩
    simp only [row, Affine.algebraEval, eval_add, eval_scale, ih]

/-- Flatten an affine expression to rational coefficients. A coefficient
with index `none` multiplies the identity. -/
def coefficients : Linear A → List (ℚ × Option A)
  | .zero => []
  | .one => [(1, none)]
  | .atom a => [(1, some a)]
  | .add p q => p.coefficients ++ q.coefficients
  | .sub p q => p.coefficients ++ q.coefficients.map (fun t => (-1 * t.1, t.2))
  | .natMul m p => p.coefficients.map (fun t => ((m : ℚ) * t.1, t.2))
  | .scale q p => p.coefficients.map (fun t => (q * t.1, t.2))

/-- Evaluate a list of coefficients, retaining all occurrences of each atom. -/
def coeffEval (X : A → R) : List (ℚ × Option A) → R
  | [] => 0
  | (q, a) :: rest => q • a.elim 1 X + coeffEval X rest

private theorem coeffEval_append (X : A → R) (p q : List (ℚ × Option A)) :
    coeffEval X (p ++ q) = coeffEval X p + coeffEval X q := by
  induction p with
  | nil => simp [coeffEval]
  | cons t p ih =>
    rcases t with ⟨c, a⟩
    simp only [List.cons_append, coeffEval, ih, add_assoc]

private theorem coeffEval_scale (X : A → R) (q : ℚ) (p : List (ℚ × Option A)) :
    coeffEval X (p.map fun t => (q * t.1, t.2)) = q • coeffEval X p := by
  induction p with
  | nil => simp [coeffEval]
  | cons t p ih =>
    rcases t with ⟨c, a⟩
    simp only [List.map_cons, coeffEval, ih, smul_add, smul_smul]

theorem eval_eq_coeffEval (X : A → R) (p : Linear A) :
    eval X p = coeffEval X p.coefficients := by
  induction p with
  | zero => rfl
  | one => simp [coefficients, coeffEval, eval]
  | atom a => simp [coefficients, coeffEval, eval]
  | add p q hp hq => simp only [coefficients, coeffEval_append, eval, hp, hq]
  | sub p q hp hq =>
    simp only [coefficients, coeffEval_append, coeffEval_scale, eval, hp, hq, neg_one_smul,
      sub_eq_add_neg]
  | natMul m p hp =>
    rw [eval, hp, coefficients, coeffEval_scale, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  | scale q p hp => simp only [coefficients, coeffEval_scale, eval, hp]

end Linear

/-- A presentation by affine rows and zero products of projection variables.
A true Boolean index complements the left factor of the zero product. -/
structure Presentation (A L Z : Type) where
  reward : A
  linear : L → Linear A
  zero : Z → A × Bool × A

/-- A realization of all the projection, affine, and zero-product relations. -/
def Presentation.Models {A L Z R : Type} [Ring R] [Algebra ℚ R] [StarRing R]
    (P : Presentation A L Z) (X : A → R) : Prop :=
  (∀ a, Projection (X a)) ∧
    (∀ l, (P.linear l).eval X = 0) ∧
    (∀ z, (if (P.zero z).2.1 then 1 - X (P.zero z).1 else X (P.zero z).1) *
      X (P.zero z).2.2 = 0)

end Networks.Dove
