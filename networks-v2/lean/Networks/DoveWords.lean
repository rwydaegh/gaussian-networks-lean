import Networks.DoveSyntax
import Mathlib.Data.List.Infix

/-! Rational word expansion and the finite product relations in Dove's reduction. -/

namespace Networks.Dove

open Matrix
open scoped Matrix

noncomputable section

variable {V J : Type} {n : ℕ}

/-- An original variable, its first or second generator, and a formal inverse bit.
The first generator is selected by `false`. -/
abbrev Letter (V : Type) := V × Bool × Bool

namespace Letter

def pos (i : V) (second : Bool) : Letter V := (i, second, false)

def flip (g : Letter V) : Letter V := (g.1, g.2.1, !g.2.2)

def eval (U : V → Bool → Mat n) (g : Letter V) : Mat n :=
  if g.2.2 then (U g.1 g.2.1)ᵀ else U g.1 g.2.1

@[simp] theorem eval_pos (U : V → Bool → Mat n) (i : V) (b : Bool) :
    eval U (pos i b) = U i b := rfl

@[simp] theorem eval_flip (U : V → Bool → Mat n) (g : Letter V) :
    eval U (flip g) = (eval U g)ᵀ := by
  rcases g with ⟨i, b, d⟩
  cases d <;> simp [eval, flip]

end Letter

abbrev Word (V : Type) := List (Letter V)

namespace Word

def eval (U : V → Bool → Mat n) : Word V → Mat n
  | [] => 1
  | g :: w => Letter.eval U g * eval U w

@[simp] theorem eval_nil (U : V → Bool → Mat n) : eval U [] = 1 := rfl

@[simp] theorem eval_singleton (U : V → Bool → Mat n) (g : Letter V) :
    eval U [g] = Letter.eval U g := by simp [eval]

theorem eval_append (U : V → Bool → Mat n) (v w : Word V) :
    eval U (v ++ w) = eval U v * eval U w := by
  induction v with
  | nil => simp
  | cons g v ih => simp only [List.cons_append, eval, ih, mul_assoc]

def adj (w : Word V) : Word V := w.reverse.map Letter.flip

theorem eval_adj (U : V → Bool → Mat n) (w : Word V) :
    eval U (adj w) = (eval U w)ᵀ := by
  induction w with
  | nil => simp [adj]
  | cons g w ih =>
    simp only [adj, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      eval_append, Letter.eval_flip, eval, transpose_mul, mul_one]
    rw [show eval U (List.map Letter.flip w.reverse) = (eval U w)ᵀ from ih]

end Word

/-- A list keeps multiplicities in the expansion, including repeated occurrences of a word. -/
abbrev Affine (V : Type) := List (ℚ × Word V)

namespace Affine

def eval (Y : Word V → Mat n) : Affine V → Mat n
  | [] => 0
  | (q, w) :: a => (q : ℝ) • Y w + eval Y a

theorem eval_congr {Y Z : Word V → Mat n} (a : Affine V)
    (h : ∀ t ∈ a, Y t.2 = Z t.2) : eval Y a = eval Z a := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    rcases t with ⟨q, w⟩
    change (q : ℝ) • Y w + eval Y a = (q : ℝ) • Z w + eval Z a
    rw [h (q, w) (List.mem_cons_self ..), ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem eval_append (Y : Word V → Mat n) (a b : Affine V) :
    eval Y (a ++ b) = eval Y a + eval Y b := by
  induction a with
  | nil => simp [eval]
  | cons t a ih =>
    rcases t with ⟨q, w⟩
    simp only [List.cons_append, eval, ih, add_assoc]

private def mulTerm (t : ℚ × Word V) (b : Affine V) : Affine V :=
  b.map fun s => (t.1 * s.1, t.2 ++ s.2)

def mul (a b : Affine V) : Affine V := a.flatMap fun t => mulTerm t b

private theorem eval_mulTerm (U : V → Bool → Mat n) (t : ℚ × Word V) (b : Affine V) :
    eval (Word.eval U) (mulTerm t b) = ((t.1 : ℝ) • Word.eval U t.2) * eval (Word.eval U) b := by
  induction b with
  | nil => simp [mulTerm, eval]
  | cons s b ih =>
    rcases s with ⟨q, w⟩
    change ((t.1 * q : ℚ) : ℝ) • Word.eval U (t.2 ++ w) + eval (Word.eval U) (mulTerm t b) =
      ((t.1 : ℝ) • Word.eval U t.2) * ((q : ℝ) • Word.eval U w + eval (Word.eval U) b)
    simp only [ih, mul_add, Matrix.smul_mul, Matrix.mul_smul, Word.eval_append, Rat.cast_mul,
      smul_smul, mul_comm (q : ℝ)]

theorem eval_mul (U : V → Bool → Mat n) (a b : Affine V) :
    eval (Word.eval U) (mul a b) = eval (Word.eval U) a * eval (Word.eval U) b := by
  induction a with
  | nil => simp [mul, eval]
  | cons t a ih =>
    rcases t with ⟨q, w⟩
    change eval (Word.eval U) (mulTerm (q, w) b ++ mul a b) =
      ((q : ℝ) • Word.eval U w + eval (Word.eval U) a) * eval (Word.eval U) b
    rw [eval_append, eval_mulTerm, ih, add_mul]

def adj (a : Affine V) : Affine V := a.map fun t => (t.1, Word.adj t.2)

theorem eval_adj (U : V → Bool → Mat n) (a : Affine V) :
    eval (Word.eval U) (adj a) = (eval (Word.eval U) a)ᵀ := by
  induction a with
  | nil => simp [adj, eval]
  | cons t a ih =>
    rcases t with ⟨q, w⟩
    change (q : ℝ) • Word.eval U (Word.adj w) + eval (Word.eval U) (adj a) =
      ((q : ℝ) • Word.eval U w + eval (Word.eval U) a)ᵀ
    rw [Word.eval_adj, ih, transpose_add, transpose_smul]

end Affine

/-- Recover a variable from its orthogonal generators. Only the projection case
requires the first generator to square to the identity. -/
def decode (kind : V → Kind) (U : V → Bool → Mat n) (i : V) : Mat n :=
  match kind i with
  | .proj => (1 / 2 : ℝ) • (1 + U i false)
  | .contr => (1 / 2 : ℝ) • (U i false + U i true)
  | .symm => (1 / 2 : ℝ) • (U i false + (U i false)ᵀ)

def Expr.expand (kind : V → Kind) : Expr V → Affine V
  | .var i =>
    match kind i with
    | .proj => [(1 / 2, []), (1 / 2, [Letter.pos i false])]
    | .contr => [(1 / 2, [Letter.pos i false]), (1 / 2, [Letter.pos i true])]
    | .symm => [(1 / 2, [Letter.pos i false]), (1 / 2, [Letter.flip (Letter.pos i false)])]
  | .const q => [(q, [])]
  | .add p q => p.expand kind ++ q.expand kind
  | .mul p q => (p.expand kind).mul (q.expand kind)
  | .adj p => (p.expand kind).adj

/-- Evaluating the rational expansion recovers the original polynomial.
This identity holds before any orthogonality or involution relations are imposed. -/
theorem Expr.eval_expand (kind : V → Kind) (U : V → Bool → Mat n) (p : Expr V) :
    Affine.eval (Word.eval U) (p.expand kind) = p.eval (decode kind U) := by
  induction p with
  | var i =>
    cases h : kind i <;>
      norm_num [expand, eval, decode, h, Affine.eval, smul_add]
  | const q => simp [expand, eval, Affine.eval]
  | add p q hp hq => simp only [expand, Affine.eval_append, hp, hq, eval]
  | mul p q hp hq => simp only [expand, Affine.eval_mul, hp, hq, eval]
  | adj p hp => simp only [expand, Affine.eval_adj, hp, eval]

namespace System

variable (S : System V J) [Fintype V] [Fintype J] [DecidableEq V]

/-- Words used in the reduction. The singleton words include both orientations
of each generator. The only other words needed are prefixes of residual terms. -/
def words : Finset (Word V) :=
  {[]} ∪ (Finset.univ.image fun g : Letter V => [g]) ∪
    (Finset.univ.biUnion fun j : J =>
      ((S.residual j).expand S.kind).toFinset.biUnion fun t => t.2.inits.toFinset)

@[simp] theorem nil_mem_words : [] ∈ S.words := by simp [words]

@[simp] theorem singleton_mem_words (g : Letter V) : [g] ∈ S.words := by
  unfold words
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨g, Finset.mem_univ _, rfl⟩))

theorem prefix_mem_words {j : J} {t : ℚ × Word V}
    (ht : t ∈ (S.residual j).expand S.kind) {w : Word V} (hw : w <+: t.2) :
    w ∈ S.words := by
  classical
  unfold words
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨t, List.mem_toFinset.mpr ht, List.mem_toFinset.mpr ((List.mem_inits _ _).mpr hw)⟩⟩

theorem prefix_closed {u w : Word V} (hw : w ∈ S.words) (hu : u <+: w) :
    u ∈ S.words := by
  classical
  simp only [words, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits] at hw
  rcases hw with (rfl | ⟨g, rfl⟩) | ⟨j, t, ht, hw⟩
  · simp [List.eq_nil_of_prefix_nil hu]
  · rcases u with _ | ⟨f, u⟩
    · exact S.nil_mem_words
    · obtain ⟨tail, h⟩ := hu
      simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at h
      obtain ⟨rfl, rfl, _⟩ := h
      exact S.singleton_mem_words _
  · exact S.prefix_mem_words ht (hu.trans hw)

/-- A finite family of triangle relations. The first set contains exactly the
one-letter extensions between listed words. The other sets provide the inverse,
involution, and identity products. -/
def triples : Finset (Word V × Word V × Word V) := by
  classical
  exact ((S.words ×ˢ (Finset.univ : Finset (Letter V))).filter
    (fun p => p.1 ++ [p.2] ∈ S.words)).image (fun p => (p.1, [p.2], p.1 ++ [p.2])) ∪
  ((Finset.univ : Finset (Letter V)).image fun g => ([g], [Letter.flip g], [])) ∪
  ((Finset.univ : Finset V).filter (fun i => S.kind i = .proj)).image
    (fun i => ([Letter.pos i false], [Letter.pos i false], [])) ∪
  (S.words.image fun w => (w, [], w)) ∪ (S.words.image fun w => ([], w, w))

theorem prefix_triple {w : Word V} {g : Letter V} (hw : w ∈ S.words)
    (h : w ++ [g] ∈ S.words) : (w, [g], w ++ [g]) ∈ S.triples := by
  classical
  unfold triples
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨(w, g),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, Finset.mem_univ _⟩, h⟩, rfl⟩

theorem inverse_triple (g : Letter V) : ([g], [Letter.flip g], []) ∈ S.triples := by
  classical
  unfold triples
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩

theorem involution_triple (i : V) (h : S.kind i = .proj) :
    ([Letter.pos i false], [Letter.pos i false], []) ∈ S.triples := by
  classical
  unfold triples
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem left_identity_triple {w : Word V} (hw : w ∈ S.words) : ([], w, w) ∈ S.triples := by
  classical
  unfold triples
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨w, hw, rfl⟩

theorem right_identity_triple {w : Word V} (hw : w ∈ S.words) : (w, [], w) ∈ S.triples := by
  classical
  unfold triples
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨w, hw, rfl⟩

private theorem triple_cases (t : Word V × Word V × Word V) :
    t ∈ S.triples ↔
      ((((∃ p : Word V × Letter V, (p.1 ∈ S.words ∧ p.1 ++ [p.2] ∈ S.words) ∧
              (p.1, [p.2], p.1 ++ [p.2]) = t) ∨
          (∃ g : Letter V, ([g], [Letter.flip g], []) = t)) ∨
        (∃ i : V, S.kind i = .proj ∧ ([Letter.pos i false], [Letter.pos i false], []) = t)) ∨
        (∃ w ∈ S.words, (w, [], w) = t)) ∨
        (∃ w ∈ S.words, ([], w, w) = t) := by
  classical
  simp only [triples, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true, true_and]

/-- Every triangle only uses words in the finite set of the encoding. -/
theorem triple_words {t : Word V × Word V × Word V} (ht : t ∈ S.triples) :
    t.1 ∈ S.words ∧ t.2.1 ∈ S.words ∧ t.2.2 ∈ S.words := by
  rcases (S.triple_cases t).mp ht with ((((h | h) | h) | h) | h)
  · obtain ⟨⟨w, g⟩, ⟨hw, hwg⟩, rfl⟩ := h
    exact ⟨hw, S.singleton_mem_words g, hwg⟩
  · obtain ⟨g, rfl⟩ := h
    simp
  · obtain ⟨i, _, rfl⟩ := h
    simp
  · obtain ⟨w, hw, rfl⟩ := h
    simp [hw]
  · obtain ⟨w, hw, rfl⟩ := h
    simp [hw]

/-- The actual products of orthogonal generators satisfy all of the triangles. -/
theorem eval_triple (U : V → Bool → Mat n)
    (hU : ∀ i b, (U i b)ᵀ * U i b = 1)
    (hsq : ∀ i, S.kind i = .proj → U i false * U i false = 1)
    {t : Word V × Word V × Word V} (ht : t ∈ S.triples) :
    Word.eval U t.1 * Word.eval U t.2.1 = Word.eval U t.2.2 := by
  rcases (S.triple_cases t).mp ht with ((((h | h) | h) | h) | h)
  · obtain ⟨⟨w, g⟩, _, rfl⟩ := h
    exact (Word.eval_append U w [g]).symm
  · obtain ⟨⟨i, b, d⟩, rfl⟩ := h
    cases d with
    | false =>
      simpa [Letter.eval, Letter.flip] using (mul_eq_one_comm.mp (hU i b))
    | true => simpa [Letter.eval, Letter.flip] using hU i b
  · obtain ⟨i, hi, rfl⟩ := h
    simpa using hsq i hi
  · obtain ⟨w, _, rfl⟩ := h
    simp
  · obtain ⟨w, _, rfl⟩ := h
    simp

/-- Extension triangles suffice to recover every word from its singleton factors. -/
theorem word_eq_eval (Y : Word V → Mat n) (U : V → Bool → Mat n)
    (h₁ : Y [] = 1) (hg : ∀ g, Y [g] = Letter.eval U g)
    (hprod : ∀ t ∈ S.triples, Y t.1 * Y t.2.1 = Y t.2.2)
    {w : Word V} (hw : w ∈ S.words) : Y w = Word.eval U w := by
  induction w using List.reverseRecOn with
  | nil => exact h₁
  | append_singleton w g ih =>
    have hp : w ∈ S.words := S.prefix_closed hw ⟨[g], rfl⟩
    rw [← hprod _ (S.prefix_triple hp hw), ih hp, hg, Word.eval_append,
      Word.eval_singleton]

/-- An orthogonal positive singleton and its inverse triangle determine the
negative singleton as its transpose. -/
theorem singleton_eq_eval (Y : Word V → Mat n) (h₁ : Y [] = 1)
    (hU : ∀ i b, (Y [Letter.pos i b])ᵀ * Y [Letter.pos i b] = 1)
    (hprod : ∀ t ∈ S.triples, Y t.1 * Y t.2.1 = Y t.2.2)
    (g : Letter V) : Y [g] = Letter.eval (fun i b => Y [Letter.pos i b]) g := by
  rcases g with ⟨i, b, d⟩
  cases d with
  | false => rfl
  | true =>
    have hi := hprod _ (S.inverse_triple (Letter.pos i b))
    change Y [Letter.pos i b] * Y [(i, b, true)] = Y [] at hi
    change Y [(i, b, true)] = (Y [Letter.pos i b])ᵀ
    calc
      Y [(i, b, true)] = (Y [Letter.pos i b])ᵀ *
          (Y [Letter.pos i b] * Y [(i, b, true)]) := by
        rw [← mul_assoc, hU i b, one_mul]
      _ = (Y [Letter.pos i b])ᵀ := by rw [hi, h₁, mul_one]

/-- The expanded residual read from a table satisfying the product triangles
is the original residual on the tuple recovered from its orthogonal generators. -/
theorem residual_eq_eval (Y : Word V → Mat n) (h₁ : Y [] = 1)
    (hU : ∀ i b, (Y [Letter.pos i b])ᵀ * Y [Letter.pos i b] = 1)
    (hprod : ∀ t ∈ S.triples, Y t.1 * Y t.2.1 = Y t.2.2) (j : J) :
    Affine.eval Y ((S.residual j).expand S.kind) =
      (S.residual j).eval (decode S.kind fun i b => Y [Letter.pos i b]) := by
  rw [← Expr.eval_expand]
  apply Affine.eval_congr
  intro t ht
  exact S.word_eq_eval Y _ h₁ (S.singleton_eq_eval Y h₁ hU hprod) hprod
    (S.prefix_mem_words ht List.prefix_rfl)

end System

end
end Networks.Dove
