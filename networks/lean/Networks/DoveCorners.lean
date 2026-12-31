import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
The corner, product, and reward identities from Dove §2. These are ring
identities, so the hypotheses and conclusions can also be interpreted in a
rational star algebra of matrix families modulo first-order errors.
-/

namespace Networks.Dove

variable {R : Type*} [Ring R] [StarRing R]

/-- A self-adjoint idempotent. -/
structure Projection (p : R) : Prop where
  selfAdjoint : star p = p
  idempotent : p * p = p

/-- The two projection tests for a word in the `(e,f)` block. -/
structure Pair (e f : R) where
  P : R
  W : R
  pe : Projection e
  pf : Projection f
  pP : Projection P
  pW : Projection W
  orthogonal : e * f = 0
  supportP : (e + f) * P = P
  supportW : (e + f) * W = W
  affine : 3 * (2 * P - (e + f)) + 4 * (e - f) = 5 * (2 * W - (e + f))

private theorem reverse_orthogonal {e f : R} (he : Projection e) (hf : Projection f)
    (h : e * f = 0) : f * e = 0 := by
  simpa only [star_mul, he.selfAdjoint, hf.selfAdjoint, star_zero] using congrArg star h

omit [StarRing R] in
private theorem product_zero {x y f g : R} (hx : x * f = x) (hy : g * y = y)
    (hfg : f * g = 0) : x * y = 0 := by
  calc
    x * y = (x * f) * (g * y) := by rw [hx, hy]
    _ = x * (f * g) * y := by simp only [mul_assoc]
    _ = 0 := by rw [hfg, mul_zero, zero_mul]

omit [StarRing R] in
private theorem cancel_nat_mul [Algebra ℚ R] {n : ℕ} (hn : n ≠ 0) {x y : R}
    (h : (n : R) * x = (n : R) * y) : x = y := by
  have hunit : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  have hunitR : IsUnit (n : R) := by
    simpa only [map_natCast] using hunit.map (algebraMap ℚ R)
  exact hunitR.mul_left_cancel h

omit [StarRing R] in
/-- The excluded-block test provides left support on the other two blocks. -/
theorem supported_of_partition {e f g A : R} (h : e + f + g = 1) (hA : g * A = 0) :
    (e + f) * A = A := by
  calc
    (e + f) * A = (e + f + g) * A := by simp only [add_mul, hA, add_zero]
    _ = A := by rw [h, one_mul]

omit [StarRing R] in
theorem inclusion_of_zero {P B : R} (h : (1 - P) * B = 0) : P * B = B := by
  rw [sub_mul, one_mul, sub_eq_zero] at h
  exact h.symm

namespace Pair

variable {e f : R} (p : Pair e f)

def E (_p : Pair e f) : R := e + f

def D (_p : Pair e f) : R := e - f

def T : R := 2 * p.P - p.E

def V : R := 2 * p.W - p.E

def X : R := e * p.T * f

theorem orthogonal_rev (p : Pair e f) : f * e = 0 :=
  reverse_orthogonal p.pe p.pf p.orthogonal

theorem star_E : star p.E = p.E := by
  simp only [E, star_add, p.pe.selfAdjoint, p.pf.selfAdjoint]

theorem E_sq : p.E * p.E = p.E := by
  simp only [E, add_mul, mul_add, p.pe.idempotent, p.pf.idempotent,
    p.orthogonal, p.orthogonal_rev, zero_add, add_zero]

theorem D_sq : p.D * p.D = p.E := by
  simp only [D, E, sub_mul, mul_sub, p.pe.idempotent, p.pf.idempotent,
    p.orthogonal, p.orthogonal_rev, sub_zero, zero_sub, sub_neg_eq_add]

theorem star_T : star p.T = p.T := by
  simp only [T, star_sub, star_mul, star_ofNat, p.pP.selfAdjoint, p.star_E]
  noncomm_ring

theorem E_mul_P : p.E * p.P = p.P := p.supportP

theorem E_mul_W : p.E * p.W = p.W := p.supportW

theorem P_mul_E : p.P * p.E = p.P := by
  simpa only [star_mul, p.star_E, p.pP.selfAdjoint] using congrArg star p.E_mul_P

theorem W_mul_E : p.W * p.E = p.W := by
  simpa only [star_mul, p.star_E, p.pW.selfAdjoint] using congrArg star p.E_mul_W

theorem E_mul_T : p.E * p.T = p.T := by
  calc
    p.E * p.T = 2 * (p.E * p.P) - p.E * p.E := by unfold T; noncomm_ring
    _ = p.T := by simp only [p.E_mul_P, p.E_sq, T]

theorem T_mul_E : p.T * p.E = p.T := by
  simpa only [star_mul, p.star_E, p.star_T] using congrArg star p.E_mul_T

omit [StarRing R] in
private theorem square_of_supported (E A : R) (hE : E * E = E) (hA : A * A = A)
    (hl : E * A = A) (hr : A * E = A) : (2 * A - E) * (2 * A - E) = E := by
  calc
    (2 * A - E) * (2 * A - E) =
        4 * (A * A) - 2 * (E * A) - 2 * (A * E) + E * E := by noncomm_ring
    _ = E := by rw [hE, hA, hl, hr]; noncomm_ring

theorem T_sq : p.T * p.T = p.E :=
  square_of_supported p.E p.P p.E_sq p.pP.idempotent p.supportP p.P_mul_E

theorem V_sq : p.V * p.V = p.E :=
  square_of_supported p.E p.W p.E_sq p.pW.idempotent p.supportW p.W_mul_E

theorem anticomm [Algebra ℚ R] : p.T * p.D + p.D * p.T = 0 := by
  apply cancel_nat_mul (n := 12) (by decide)
  change 12 * (p.T * p.D + p.D * p.T) = 12 * 0
  have ha : 3 * p.T + 4 * p.D = 5 * p.V := p.affine
  calc
    12 * (p.T * p.D + p.D * p.T) =
        (3 * p.T + 4 * p.D) * (3 * p.T + 4 * p.D) -
          9 * (p.T * p.T) - 16 * (p.D * p.D) := by noncomm_ring
    _ = 25 * (p.V * p.V) - 9 * (p.T * p.T) - 16 * (p.D * p.D) := by
      rw [ha]
      noncomm_ring
    _ = 12 * 0 := by rw [p.T_sq, p.D_sq, p.V_sq]; noncomm_ring

theorem diagonal_e [Algebra ℚ R] : e * p.T * e = 0 := by
  have heD : e * p.D = e := by
    simp only [D, mul_sub, p.pe.idempotent, p.orthogonal, sub_zero]
  have hDe : p.D * e = e := by
    simp only [D, sub_mul, p.pe.idempotent, p.orthogonal_rev, sub_zero]
  apply cancel_nat_mul (n := 2) (by decide)
  change 2 * (e * p.T * e) = 2 * 0
  calc
    2 * (e * p.T * e) = (e * p.T) * (p.D * e) + (e * p.D) * (p.T * e) := by
      rw [heD, hDe]
      noncomm_ring
    _ = e * (p.T * p.D + p.D * p.T) * e := by noncomm_ring
    _ = 2 * 0 := by rw [p.anticomm, mul_zero, zero_mul, mul_zero]

theorem diagonal_f [Algebra ℚ R] : f * p.T * f = 0 := by
  have hfD : f * p.D = -f := by
    simp only [D, mul_sub, p.pf.idempotent, p.orthogonal_rev, zero_sub]
  have hDf : p.D * f = -f := by
    simp only [D, sub_mul, p.pf.idempotent, p.orthogonal, zero_sub]
  apply cancel_nat_mul (n := 2) (by decide)
  change 2 * (f * p.T * f) = 2 * 0
  calc
    2 * (f * p.T * f) = -((f * p.T) * (p.D * f) + (f * p.D) * (p.T * f)) := by
      rw [hfD, hDf]
      noncomm_ring
    _ = -(f * (p.T * p.D + p.D * p.T) * f) := by noncomm_ring
    _ = 2 * 0 := by rw [p.anticomm, mul_zero, zero_mul, neg_zero, mul_zero]

theorem star_X_eq : star p.X = f * p.T * e := by
  simp only [X, star_mul, p.pe.selfAdjoint, p.pf.selfAdjoint, p.star_T, mul_assoc]

theorem T_eq [Algebra ℚ R] : p.T = p.X + star p.X := by
  calc
    p.T = p.E * p.T * p.E := by rw [p.E_mul_T, p.T_mul_E]
    _ = (e * p.T * e) + (f * p.T * f) + (p.X + star p.X) := by
      rw [p.star_X_eq]
      unfold X E
      noncomm_ring
    _ = p.X + star p.X := by rw [p.diagonal_e, p.diagonal_f, zero_add, zero_add]

theorem left_X : e * p.X = p.X := by
  unfold X
  calc
    e * (e * p.T * f) = (e * e) * p.T * f := by simp only [mul_assoc]
    _ = e * p.T * f := by rw [p.pe.idempotent]

theorem right_X : p.X * f = p.X := by
  unfold X
  simp only [mul_assoc, p.pf.idempotent]

theorem left_star_X : f * star p.X = star p.X := by
  simpa only [star_mul, p.pf.selfAdjoint] using congrArg star p.right_X

theorem right_star_X : star p.X * e = star p.X := by
  simpa only [star_mul, p.pe.selfAdjoint] using congrArg star p.left_X

theorem left_T [Algebra ℚ R] : e * p.T = p.X := by
  have h : e * star p.X = 0 :=
    product_zero p.pe.idempotent p.left_star_X p.orthogonal
  rw [p.T_eq, mul_add, p.left_X, h, add_zero]

theorem right_T [Algebra ℚ R] : p.T * f = p.X := by
  have h : star p.X * f = 0 :=
    product_zero p.right_star_X p.pf.idempotent p.orthogonal
  rw [p.T_eq, add_mul, p.right_X, h, add_zero]

theorem left_T' [Algebra ℚ R] : f * p.T = star p.X := by
  simpa only [star_mul, p.star_T, p.pf.selfAdjoint] using congrArg star p.right_T

theorem right_T' [Algebra ℚ R] : p.T * e = star p.X := by
  simpa only [star_mul, p.star_T, p.pe.selfAdjoint] using congrArg star p.left_T

theorem X_mul_star [Algebra ℚ R] : p.X * star p.X = e := by
  calc
    p.X * star p.X = (e * p.T) * (p.T * e) := by rw [p.left_T, p.right_T']
    _ = e * (p.T * p.T) * e := by simp only [mul_assoc]
    _ = e := by
      simp only [p.T_sq, E, mul_add, p.pe.idempotent, p.orthogonal, add_zero]

theorem star_X_mul [Algebra ℚ R] : star p.X * p.X = f := by
  calc
    star p.X * p.X = (f * p.T) * (p.T * f) := by rw [p.left_T', p.right_T]
    _ = f * (p.T * p.T) * f := by simp only [mul_assoc]
    _ = f := by
      simp only [p.T_sq, E, mul_add, p.pf.idempotent, p.orthogonal_rev, zero_add]

end Pair

/-- The projection test for a product of words in three placements. -/
structure ProductRow {e f g : R} (a : Pair e f) (b : Pair f g) (c : Pair e g) where
  P : R
  projection : Projection P
  affine : 1 + a.T + b.T + c.T = 3 * P

theorem triangle [Algebra ℚ R] {e f g : R} {a : Pair e f} {b : Pair f g}
    {c : Pair e g} (row : ProductRow a b c) : a.X * b.X = c.X := by
  let S := 1 + a.T + b.T + c.T
  have hS : S * S = 3 * S := by
    change (1 + a.T + b.T + c.T) * (1 + a.T + b.T + c.T) =
      3 * (1 + a.T + b.T + c.T)
    rw [row.affine]
    calc
      (3 * row.P) * (3 * row.P) = 9 * (row.P * row.P) := by noncomm_ring
      _ = 3 * (3 * row.P) := by rw [row.projection.idempotent]; noncomm_ring
  have heb : e * b.T = 0 := by
    have h : e * b.E = 0 := by
      simp only [Pair.E, mul_add, a.orthogonal, c.orthogonal, add_zero]
    calc
      e * b.T = e * (b.E * b.T) := by rw [b.E_mul_T]
      _ = 0 := by rw [← mul_assoc, h, zero_mul]
  have hag : a.T * g = 0 := by
    have h : a.E * g = 0 := by
      simp only [Pair.E, add_mul, b.orthogonal, c.orthogonal, add_zero]
    calc
      a.T * g = (a.T * a.E) * g := by rw [a.T_mul_E]
      _ = 0 := by rw [mul_assoc, h, mul_zero]
  have hr : e * S = e + a.X + c.X := by
    simp only [S, mul_add, mul_one, a.left_T, c.left_T, heb, add_zero]
  have hc : S * g = g + b.X + c.X := by
    simp only [S, add_mul, one_mul, b.right_T, c.right_T, hag, add_zero]
  have hagX : a.X * g = 0 := product_zero a.right_X b.pf.idempotent b.orthogonal
  have heSg : e * S * g = c.X := by
    rw [hr]
    simp only [add_mul, c.orthogonal, hagX, c.right_X, add_zero, zero_add]
  have hebX : e * b.X = 0 := product_zero a.pe.idempotent b.left_X a.orthogonal
  have hacX : a.X * c.X = 0 := product_zero a.right_X c.left_X a.orthogonal_rev
  have hcbX : c.X * b.X = 0 := product_zero c.right_X b.left_X b.orthogonal_rev
  have hccX : c.X * c.X = 0 := product_zero c.right_X c.left_X c.orthogonal_rev
  have hprod : (e * S) * (S * g) = 2 * c.X + a.X * b.X := by
    rw [hr, hc]
    simp only [add_mul, mul_add, c.orthogonal, hebX, c.left_X, hagX, hacX,
      hcbX, hccX, c.right_X, zero_add, add_zero]
    noncomm_ring
  have hcompressed : (e * S) * (S * g) = 3 * c.X := by
    calc
      (e * S) * (S * g) = e * (S * S) * g := by simp only [mul_assoc]
      _ = 3 * (e * S * g) := by rw [hS]; noncomm_ring
      _ = 3 * c.X := by rw [heSg]
  calc
    a.X * b.X = (e * S) * (S * g) - 2 * c.X := by rw [hprod]; noncomm_ring
    _ = c.X := by rw [hcompressed]; noncomm_ring

/-- The three placements of each word, with the two sets of identity tests.
Other product tests can be supplied individually. -/
structure Words (α : Type*) (e f g : R) where
  identity : α
  p12 : α → Pair e f
  p23 : α → Pair f g
  p13 : α → Pair e g
  rightIdentity : ∀ u, ProductRow (p12 u) (p23 identity) (p13 u)
  leftIdentity : ∀ u, ProductRow (p12 identity) (p23 u) (p13 u)

namespace Words

variable {α : Type*} {e f g : R} (words : Words α e f g)

def J₂ : R := star (words.p12 words.identity).X

def J₃ : R := star (words.p13 words.identity).X

/-- Transport the `(1,2)` block of a word to the first corner. -/
def U (u : α) : R := (words.p12 u).X * words.J₂

theorem J₂_mul_star [Algebra ℚ R] : words.J₂ * star words.J₂ = f := by
  simp only [J₂, star_star, Pair.star_X_mul]

theorem star_J₂_mul [Algebra ℚ R] : star words.J₂ * words.J₂ = e := by
  simp only [J₂, star_star, Pair.X_mul_star]

theorem J₃_mul_star [Algebra ℚ R] : words.J₃ * star words.J₃ = g := by
  simp only [J₃, star_star, Pair.star_X_mul]

theorem star_J₃_mul [Algebra ℚ R] : star words.J₃ * words.J₃ = e := by
  simp only [J₃, star_star, Pair.X_mul_star]

theorem U_one [Algebra ℚ R] : words.U words.identity = e := by
  unfold U J₂
  exact (words.p12 words.identity).X_mul_star

theorem left_U (u : α) : e * words.U u = words.U u := by
  unfold U
  rw [← mul_assoc, Pair.left_X]

theorem right_U (u : α) : words.U u * e = words.U u := by
  unfold U J₂
  rw [mul_assoc, Pair.right_star_X]

theorem star_U_mul [Algebra ℚ R] (u : α) : star (words.U u) * words.U u = e := by
  calc
    star (words.U u) * words.U u =
        star words.J₂ * (star (words.p12 u).X * (words.p12 u).X) * words.J₂ := by
      simp only [U, star_mul, mul_assoc]
    _ = e := by
      rw [Pair.star_X_mul, mul_assoc]
      exact ((congrArg (star words.J₂ * ·) (words.p12 words.identity).left_star_X)).trans
        words.star_J₂_mul

theorem U_mul_star [Algebra ℚ R] (u : α) : words.U u * star (words.U u) = e := by
  calc
    words.U u * star (words.U u) =
        (words.p12 u).X * (words.J₂ * star words.J₂) * star (words.p12 u).X := by
      simp only [U, star_mul, mul_assoc]
    _ = e := by rw [words.J₂_mul_star, Pair.right_X, Pair.X_mul_star]

theorem J₂_eq [Algebra ℚ R] :
    words.J₂ = (words.p23 words.identity).X * words.J₃ := by
  have href := triangle (words.rightIdentity words.identity)
  calc
    words.J₂ = words.J₂ * ((words.p13 words.identity).X * words.J₃) := by
      rw [show (words.p13 words.identity).X * words.J₃ = e from
        (words.p13 words.identity).X_mul_star]
      exact (words.p12 words.identity).right_star_X.symm
    _ = (words.J₂ * (words.p12 words.identity).X) *
        ((words.p23 words.identity).X * words.J₃) := by
      rw [← href]
      simp only [mul_assoc]
    _ = (words.p23 words.identity).X * words.J₃ := by
      rw [show words.J₂ * (words.p12 words.identity).X = f from
        (words.p12 words.identity).star_X_mul, ← mul_assoc, Pair.left_X]

theorem U_eq_13 [Algebra ℚ R] (u : α) : words.U u = (words.p13 u).X * words.J₃ := by
  rw [U, words.J₂_eq, ← mul_assoc, triangle (words.rightIdentity u)]

theorem U_eq_23 [Algebra ℚ R] (u : α) :
    words.U u = star words.J₂ * (words.p23 u).X * words.J₃ := by
  rw [words.U_eq_13, ← triangle (words.leftIdentity u)]
  simp only [J₂, star_star]

theorem U_mul [Algebra ℚ R] {u v w : α}
    (row : ProductRow (words.p12 u) (words.p23 v) (words.p13 w)) :
    words.U u * words.U v = words.U w := by
  calc
    words.U u * words.U v =
        ((words.p12 u).X * (words.J₂ * star words.J₂)) *
          (words.p23 v).X * words.J₃ := by
      have h := words.U_eq_23 v
      calc
        words.U u * words.U v = words.U u * (star words.J₂ * (words.p23 v).X * words.J₃) :=
          congrArg (words.U u * ·) h
        _ = _ := by simp only [U, mul_assoc]
    _ = words.U w := by
      rw [words.J₂_mul_star, Pair.right_X, triangle row, words.U_eq_13]

open scoped BigOperators in
/-- Compressing an affine row to its off-diagonal block gives the corresponding
linear relation on the transported words. The identity word represents constants. -/
theorem affine_words [Algebra ℚ R] {ι : Type*} (s : Finset ι) (a : ι → ℚ) (w : ι → α)
    (h : ∑ i ∈ s, a i • (words.p12 (w i)).T = 0) :
    ∑ i ∈ s, a i • words.U (w i) = 0 := by
  have hcompressed := congrArg (fun x : R => e * x * f * words.J₂) h
  change e * (∑ i ∈ s, a i • (words.p12 (w i)).T) * f * words.J₂ = _ at hcompressed
  simpa only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Pair.X, U, mul_zero, zero_mul] using hcompressed

end Words

namespace Pair

variable {e f : R} (p : Pair e f)

theorem support_of_inclusion {B : R} (h : p.P * B = B) : p.E * B = B := by
  calc
    p.E * B = p.E * (p.P * B) := by rw [h]
    _ = B := by rw [← mul_assoc, p.E_mul_P, h]

theorem T_mul_of_inclusion {B : R} (h : p.P * B = B) : p.T * B = B := by
  calc
    p.T * B = 2 * (p.P * B) - p.E * B := by unfold T; noncomm_ring
    _ = B := by rw [p.support_of_inclusion h, h]; noncomm_ring

theorem X_mul_of_inclusion [Algebra ℚ R] {B : R} (h : p.P * B = B) :
    p.X * (f * B) = e * B := by
  rw [← mul_assoc, p.right_X, ← p.left_T, mul_assoc, p.T_mul_of_inclusion h]

theorem star_X_mul_of_inclusion [Algebra ℚ R] {B : R} (h : p.P * B = B) :
    star p.X * (e * B) = f * B := by
  rw [← mul_assoc, p.right_star_X, ← p.left_T', mul_assoc, p.T_mul_of_inclusion h]

private theorem compress_gram {q B : R} (hq : Projection q) (hb : Projection B) :
    star (q * B) * (q * B) = B * (q * B) := by
  rw [star_mul, hq.selfAdjoint, hb.selfAdjoint]
  calc
    (B * q) * (q * B) = B * (q * q) * B := by simp only [mul_assoc]
    _ = B * (q * B) := by rw [hq.idempotent, mul_assoc]

/-- The reward inclusion gives a scaled isometry into the first corner.
Its image is fixed by the reward word. -/
theorem reward [Algebra ℚ R] (q : Pair e f) {B : R} (hb : Projection B)
    (hpB : p.P * B = B) (hqB : q.P * B = B) :
    2 • (star (e * B) * (e * B)) = B ∧
      (q.X * star p.X) * (e * B) = e * B := by
  have hD₂ := p.star_X_mul_of_inclusion hpB
  have hGram : star (f * B) * (f * B) = star (e * B) * (e * B) := by
    calc
      star (f * B) * (f * B) = star (star p.X * (e * B)) * (star p.X * (e * B)) := by
        rw [hD₂]
      _ = star (e * B) * (p.X * star p.X) * (e * B) := by
        simp only [star_mul, star_star, mul_assoc]
      _ = star (e * B) * (e * B) := by
        rw [p.X_mul_star, mul_assoc, ← mul_assoc e e B, p.pe.idempotent]
  constructor
  · have hsum : B * (e * B) + B * (f * B) = B := by
      rw [← mul_add, ← add_mul, ← show p.E = e + f from rfl, p.support_of_inclusion hpB,
        hb.idempotent]
    simpa only [← compress_gram p.pe hb, ← compress_gram p.pf hb, hGram, two_nsmul] using hsum
  · rw [mul_assoc, hD₂, q.X_mul_of_inclusion hqB]

end Pair

namespace Words

variable {α : Type*} {e f g : R} (words : Words α e f g)

theorem reward [Algebra ℚ R] (r : α) {B : R} (hb : Projection B)
    (hpB : (words.p12 words.identity).P * B = B) (hqB : (words.p12 r).P * B = B) :
    2 • (star (e * B) * (e * B)) = B ∧ words.U r * (e * B) = e * B :=
  (words.p12 words.identity).reward (words.p12 r) hb hpB hqB

/-- Any representative of the projection reconstructed from the reward sign
fixes the first-corner readout whenever its double equals `e + U r`. -/
theorem R₀_mul_readout [Algebra ℚ R] (r : α) {B R₀ : R} (hb : Projection B)
    (hpB : (words.p12 words.identity).P * B = B) (hqB : (words.p12 r).P * B = B)
    (hR₀ : 2 * R₀ = e + words.U r) : R₀ * (e * B) = e * B := by
  apply cancel_nat_mul (n := 2) (by decide)
  change 2 * (R₀ * (e * B)) = 2 * (e * B)
  rw [← mul_assoc, hR₀, add_mul, ← mul_assoc e e B, (words.p12 r).pe.idempotent,
    (words.reward r hb hpB hqB).2, two_mul]

/-- The projection associated with an involutive reward word in the first corner. -/
def R₀ [Algebra ℚ R] (r : α) : R := (1 / 2 : ℚ) • (e + words.U r)

theorem double_R₀ [Algebra ℚ R] (r : α) : 2 * words.R₀ r = e + words.U r := by
  unfold R₀
  calc
    2 * ((1 / 2 : ℚ) • (e + words.U r)) =
        ((2 : ℚ) * (1 / 2)) • (e + words.U r) := by
      rw [← smul_smul]
      simp only [Algebra.smul_def, map_ofNat]
    _ = _ := by norm_num

theorem projection_R₀ [Algebra ℚ R] [StarModule ℚ R] (r : α)
    (h : words.U r * words.U r = e) : Projection (words.R₀ r) := by
  have hstar : star (words.U r) * e = star (words.U r) := by
    simpa only [star_mul, (words.p12 r).pe.selfAdjoint] using congrArg star (words.left_U r)
  have hu : star (words.U r) = words.U r := by
    calc
      star (words.U r) = star (words.U r) * (words.U r * words.U r) := by rw [h, hstar]
      _ = e * words.U r := by rw [← mul_assoc, words.star_U_mul]
      _ = words.U r := words.left_U r
  constructor
  · simp only [R₀, star_smul, star_trivial, star_add, (words.p12 r).pe.selfAdjoint, hu]
  · apply cancel_nat_mul (n := 2) (by decide)
    apply cancel_nat_mul (n := 2) (by decide)
    change 2 * (2 * (words.R₀ r * words.R₀ r)) = 2 * (2 * words.R₀ r)
    calc
      2 * (2 * (words.R₀ r * words.R₀ r)) =
          (2 * words.R₀ r) * (2 * words.R₀ r) := by noncomm_ring
      _ = 2 * (2 * words.R₀ r) := by
        rw [words.double_R₀]
        calc
          (e + words.U r) * (e + words.U r) =
              (e * e) + (e * words.U r) + (words.U r * e) + (words.U r * words.U r) := by
            noncomm_ring
          _ = 2 * (e + words.U r) := by
            rw [(words.p12 r).pe.idempotent, words.left_U, words.right_U, h]
            noncomm_ring

theorem R₀_readout [Algebra ℚ R] (r : α) {B : R} (hb : Projection B)
    (hpB : (words.p12 words.identity).P * B = B) (hqB : (words.p12 r).P * B = B) :
    words.R₀ r * (e * B) = e * B :=
  words.R₀_mul_readout r hb hpB hqB (words.double_R₀ r)

end Words

end Networks.Dove
