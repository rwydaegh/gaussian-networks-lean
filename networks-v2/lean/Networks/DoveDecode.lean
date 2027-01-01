import Networks.DoveWords
import Networks.DoveOrthogonal
import Networks.DoveQuotient

/-! Decoding orthogonal generators and evaluating residuals on bounded matrix families. -/

namespace Networks.Dove

open Matrix
open scoped Matrix

noncomputable section

variable {V J I : Type} {n : I → ℕ}

private theorem atIndex_smul (q : ℚ) (A : BoundedFamily n) (k : I) :
    (q • A).atIndex k = (q : ℝ) • A.atIndex k := by
  change familyEval k (q • A) = (q : ℝ) • familyEval k A
  rw [map_smul]
  simpa using ratCast_smul_eq ℚ ℝ q (familyEval k A)

private theorem atIndex_one (k : I) :
    (1 : BoundedFamily n).atIndex k = (1 : Mat (n k)) := rfl

private theorem atIndex_add (A B : BoundedFamily n) (k : I) :
    (A + B).atIndex k = A.atIndex k + B.atIndex k := rfl

private theorem atIndex_mul (A B : BoundedFamily n) (k : I) :
    (A * B).atIndex k = A.atIndex k * B.atIndex k := rfl

private theorem atIndex_star (A : BoundedFamily n) (k : I) :
    (star A).atIndex k = (A.atIndex k)ᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial _

/-- Decode pointwise using the rational star algebra operations on a bounded family. -/
def decodedFamily (kind : V → Kind) (U : V → Bool → BoundedFamily n) (i : V) :
    BoundedFamily n :=
  match kind i with
  | .proj => (1 / 2 : ℚ) • (1 + U i false)
  | .contr => (1 / 2 : ℚ) • (U i false + U i true)
  | .symm => (1 / 2 : ℚ) • (U i false + star (U i false))

@[simp] theorem decodedFamily_atIndex (kind : V → Kind)
    (U : V → Bool → BoundedFamily n) (i : V) (k : I) :
    (decodedFamily kind U i).atIndex k = decode kind (fun x b => (U x b).atIndex k) i := by
  cases h : kind i <;>
    simp [decodedFamily, decode, h, atIndex_smul, atIndex_one, atIndex_add, atIndex_star]

/-- Every variable decoded from exact orthogonal generators has its required domain. -/
theorem System.valid_decode {d : ℕ} (S : System V J) {U : V → Bool → Mat d}
    (hU : ∀ i b, IsOrthogonal (U i b))
    (hsq : ∀ i, S.kind i = .proj → U i false * U i false = 1) : S.Valid (decode S.kind U) := by
  intro i
  cases h : S.kind i with
  | proj =>
    simpa [Kind.Valid, decode, h] using projection_of_orthogonal_involution (hU i false) (hsq i h)
  | contr =>
    simpa [Kind.Valid, decode, h, IsContraction] using
      isContraction_average (hU i false).isContraction (hU i true).isContraction
  | symm =>
    have hv := isContraction_symmetricPart (hU i false)
    simpa [Kind.Valid, decode, h, IsContraction] using And.intro hv.2 hv.1

/-- Interpret the polynomial in the rational star algebra of bounded families. -/
def Expr.familyEval (X : V → BoundedFamily n) : Expr V → BoundedFamily n
  | .var i => X i
  | .const q => q • 1
  | .add p q => p.familyEval X + q.familyEval X
  | .mul p q => p.familyEval X * q.familyEval X
  | .adj p => star (p.familyEval X)

@[simp] theorem Expr.familyEval_atIndex (X : V → BoundedFamily n) (p : Expr V) (k : I) :
    (p.familyEval X).atIndex k = p.eval (fun i => (X i).atIndex k) := by
  induction p with
  | var i => rfl
  | const q => simp only [familyEval, eval, atIndex_smul, atIndex_one]
  | add p q hp hq => simp only [familyEval, eval, atIndex_add, hp, hq]
  | mul p q hp hq => simp only [familyEval, eval, atIndex_mul, hp, hq]
  | adj p hp => simp only [familyEval, eval, atIndex_star, hp]

/-- The designated projection is the half-sum of identity and its first
generator, also after passing to the error quotient. -/
theorem System.quotientMap_decode_reward (S : System V J)
    (ε : I → ℝ) (hε : ∀ k, 0 ≤ ε k) (U : V → Bool → BoundedFamily n) :
    2 * quotientMap ε hε (decodedFamily S.kind U S.reward) =
      1 + quotientMap ε hε (U S.reward false) := by
  suffices h : (2 : BoundedFamily n) * decodedFamily S.kind U S.reward = 1 + U S.reward false by
    simpa only [two_mul, map_add, map_one] using congrArg (quotientMap ε hε) h
  rw [decodedFamily, S.reward_proj, two_mul, ← two_smul ℚ, smul_smul]
  norm_num

/-- Multiply signed generators in a monoid with star. The negative orientation
uses the star of its generator. -/
def Word.starEval {A : Type*} [Monoid A] [Star A] (U : V → Bool → A) : Word V → A
  | [] => 1
  | g :: w => (if g.2.2 then star (U g.1 g.2.1) else U g.1 g.2.1) * starEval U w

theorem Word.starEval_append {A : Type*} [Monoid A] [Star A] (U : V → Bool → A)
    (u w : Word V) : starEval U (u ++ w) = starEval U u * starEval U w := by
  induction u with
  | nil => simp [starEval]
  | cons g u ih => simp only [List.cons_append, starEval, ih, mul_assoc]

/-- The product triangles recover every listed word over any monoid with star.
Only the left inverse relation for each positive generator is needed. -/
theorem System.quotient_word_eq_starEval (S : System V J)
    [Fintype V] [Fintype J] [DecidableEq V]
    {A : Type*} [Monoid A] [Star A] (Y : Word V → A) (U : V → Bool → A)
    (h₁ : Y [] = 1) (hgen : ∀ i b, Y [Letter.pos i b] = U i b)
    (hU : ∀ i b, star (U i b) * U i b = 1)
    (hprod : ∀ t ∈ S.triples, Y t.1 * Y t.2.1 = Y t.2.2)
    (w : Word V) (hw : w ∈ S.words) : Y w = Word.starEval U w := by
  have hg (g : Letter V) : Y [g] = Word.starEval U [g] := by
    rcases g with ⟨i, b, d⟩
    cases d with
    | false => simpa [Word.starEval, Letter.pos] using hgen i b
    | true =>
      have hi := hprod _ (S.inverse_triple (Letter.pos i b))
      change Y [Letter.pos i b] * Y [(i, b, true)] = Y [] at hi
      rw [hgen, h₁] at hi
      simp only [Word.starEval, ite_true, mul_one]
      calc
        Y [(i, b, true)] = star (U i b) * (U i b * Y [(i, b, true)]) := by
          rw [← mul_assoc, hU, one_mul]
        _ = star (U i b) := by rw [hi, mul_one]
  induction w using List.reverseRecOn with
  | nil => exact h₁
  | append_singleton w g ih =>
    have hp : w ∈ S.words := S.prefix_closed hw ⟨[g], rfl⟩
    rw [← hprod _ (S.prefix_triple hp hw), ih hp, hg, Word.starEval_append]

@[simp] theorem Word.starEval_atIndex (U : V → Bool → BoundedFamily n) (w : Word V) (k : I) :
    (starEval U w).atIndex k = eval (fun i b => (U i b).atIndex k) w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rcases g with ⟨i, b, d⟩
    cases d <;> simp [starEval, eval, Letter.eval, atIndex_mul, atIndex_star, ih]

@[simp] theorem Word.quotientMap_starEval (ε : I → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (U : V → Bool → BoundedFamily n) (w : Word V) :
    quotientMap ε hε (starEval U w) = starEval (fun i b => quotientMap ε hε (U i b)) w := by
  induction w with
  | nil => simp [starEval]
  | cons g w ih =>
    rcases g with ⟨i, b, d⟩
    cases d <;> simp [starEval, ih, map_star]

/-- Evaluate an affine word list in a rational algebra. -/
def Affine.algebraEval {A : Type*} [Ring A] [Algebra ℚ A] (Y : Word V → A) : Affine V → A
  | [] => 0
  | (q, w) :: row => q • Y w + algebraEval Y row

theorem Affine.algebraEval_congr {A : Type*} [Ring A] [Algebra ℚ A]
    {Y Z : Word V → A} (row : Affine V) (h : ∀ t ∈ row, Y t.2 = Z t.2) :
    algebraEval Y row = algebraEval Z row := by
  induction row with
  | nil => rfl
  | cons t row ih =>
    rcases t with ⟨q, w⟩
    change q • Y w + algebraEval Y row = q • Z w + algebraEval Z row
    rw [h (q, w) (List.mem_cons_self ..), ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

@[simp] theorem Affine.algebraEval_atIndex (Y : Word V → BoundedFamily n) (row : Affine V)
    (k : I) : (algebraEval Y row).atIndex k = Affine.eval (fun w => (Y w).atIndex k) row := by
  induction row with
  | nil => rfl
  | cons t row ih =>
    rcases t with ⟨q, w⟩
    simp only [algebraEval, Affine.eval, atIndex_add, atIndex_smul, ih]

@[simp] theorem Affine.quotientMap_algebraEval (ε : I → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (Y : Word V → BoundedFamily n) (row : Affine V) :
    quotientMap ε hε (algebraEval Y row) = algebraEval (fun w => quotientMap ε hε (Y w)) row := by
  induction row with
  | nil => simp [algebraEval]
  | cons t row ih =>
    rcases t with ⟨q, w⟩
    simp only [algebraEval, map_add, map_smul, ih]

/-- The pointwise expansion is an equality of bounded representatives. -/
theorem Expr.familyEval_decode (kind : V → Kind) (U : V → Bool → BoundedFamily n)
    (p : Expr V) :
    p.familyEval (decodedFamily kind U) = Affine.algebraEval (Word.starEval U) (p.expand kind) := by
  apply Subtype.ext
  funext k
  change (p.familyEval (decodedFamily kind U)).atIndex k =
    (Affine.algebraEval (Word.starEval U) (p.expand kind)).atIndex k
  simpa only [familyEval_atIndex, decodedFamily_atIndex, Affine.algebraEval_atIndex,
    Word.starEval_atIndex] using (p.eval_expand kind fun i b => (U i b).atIndex k).symm

/-- A zero row in the error quotient restores a zero original residual there,
provided the word values agree with the products of the decoded generators. -/
theorem System.quotientMap_residual_eq_zero (S : System V J)
    [Fintype V] [Fintype J] [DecidableEq V] (ε : I → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (U : V → Bool → BoundedFamily n) (Y : Word V → ErrorQuotient n ε hε)
    (hword : ∀ w ∈ S.words, Y w = Word.starEval (fun i b => quotientMap ε hε (U i b)) w)
    (j : J) (hrow : Affine.algebraEval Y ((S.residual j).expand S.kind) = 0) :
    quotientMap ε hε ((S.residual j).familyEval (decodedFamily S.kind U)) = 0 := by
  rw [Expr.familyEval_decode, Affine.quotientMap_algebraEval]
  simp only [Word.quotientMap_starEval]
  refine (Affine.algebraEval_congr _ fun t ht => (hword t.2 ?_).symm).trans hrow
  exact S.prefix_mem_words ht List.prefix_rfl

end
end Networks.Dove
