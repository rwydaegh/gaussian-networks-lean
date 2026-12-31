import Mathlib

/-!
The signed-row reduction for Dove, over a rational star algebra.
Each joint question supplies one orthogonal partition indexed by bit strings.
The proof uses the action of a single sign on that partition at a time.
-/

open scoped BigOperators

namespace Networks.Dove

/-- Labels for the outcomes of a joint question with (k) Boolean coordinates. -/
abbrev Bits (k : ℕ) := Fin k → Bool

/-- Apply the sign encoded by a bit, with `false` encoding (+1). -/
def signed {R : Type*} [Neg R] (b : Bool) (x : R) : R :=
  if b then -x else x

variable {R : Type*} [Ring R] {k : ℕ}

private theorem signed_mul (b : Bool) (x y : R) :
    signed b x * y = signed b (x * y) := by
  cases b <;> simp [signed]

private theorem mul_signed (b : Bool) (x y : R) :
    x * signed b y = signed b (x * y) := by
  cases b <;> simp [signed]

private theorem signed_signed (b : Bool) (x : R) : signed b (signed b x) = x := by
  cases b <;> simp [signed]

private theorem star_signed [StarRing R] (b : Bool) (x : R) : star (signed b x) = signed b (star x) := by
  cases b <;> simp [signed]

private theorem eq_zero_of_signs_ne [Algebra ℚ R] {b c : Bool} (hne : b ≠ c) {x : R}
    (h : signed b x = signed c x) : x = 0 := by
  have hn : x = -x := by
    cases b <;> cases c
    · exact (hne rfl).elim
    · simpa only [signed, Bool.false_eq_true, ite_false, ite_true] using h
    · simpa only [signed, Bool.false_eq_true, ite_false, ite_true] using h.symm
    · exact (hne rfl).elim
  have h2 : (2 : ℚ) • x = 0 := by
    calc
      (2 : ℚ) • x = x + x := two_smul ℚ x
      _ = x + -x := congrArg (fun y => x + y) hn
      _ = 0 := add_neg_cancel x
  calc
    x = (1/2 : ℚ) • ((2 : ℚ) • x) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]

/-- The comparison data for a simultaneous question and its named binary occurrences. -/
structure JointContext (R Ω V : Type*) [Ring R] [Fintype Ω] where
  outcome : Ω → R
  positive : V → R
  negative : V → R
  bit : Ω → V → Bool
  sum_outcome : ∑ a, outcome a = 1
  binary_sum : ∀ v, positive v + negative v = 1
  forbidden : ∀ a v, (if bit a v then negative v else positive v) * outcome a = 0

namespace JointContext

variable {Ω V : Type*} [Fintype Ω] (Q : JointContext R Ω V)

theorem mul_outcome (a : Ω) (v : V) :
    Q.positive v * Q.outcome a = if Q.bit a v then Q.outcome a else 0 := by
  have hf := Q.forbidden a v
  cases h : Q.bit a v
  · simpa [h] using hf
  · have hs : Q.positive v * Q.outcome a + Q.negative v * Q.outcome a = Q.outcome a := by
      rw [← add_mul, Q.binary_sum, one_mul]
    have hn : Q.negative v * Q.outcome a = 0 := by simpa [h] using hf
    simpa [hn] using hs

theorem eq_of_mul_outcome {x y : R}
    (h : ∀ a, x * Q.outcome a = y * Q.outcome a) : x = y := by
  calc
    x = x * ∑ a, Q.outcome a := by rw [Q.sum_outcome, mul_one]
    _ = y * ∑ a, Q.outcome a := by simp only [Finset.mul_sum, h]
    _ = y := by rw [Q.sum_outcome, mul_one]

theorem mul_mul_outcome (a : Ω) (u v : V) :
    (Q.positive u * Q.positive v) * Q.outcome a =
      if Q.bit a u && Q.bit a v then Q.outcome a else 0 := by
  rw [mul_assoc, Q.mul_outcome]
  cases hu : Q.bit a u <;> cases hv : Q.bit a v <;>
    simp [Q.mul_outcome, hu]

/-- Every pair of named projections in a simultaneous question commutes. -/
theorem commute (u v : V) : Commute (Q.positive u) (Q.positive v) := by
  show Q.positive u * Q.positive v = Q.positive v * Q.positive u
  apply Q.eq_of_mul_outcome
  intro a
  rw [Q.mul_mul_outcome, Q.mul_mul_outcome, Bool.and_comm]

/-- The Boolean AND clauses give the product equation in the ring. -/
theorem and_eq (u v w : V) (h : ∀ a, Q.bit a w = (Q.bit a u && Q.bit a v)) :
    Q.positive u * Q.positive v = Q.positive w := by
  apply Q.eq_of_mul_outcome
  intro a
  rw [Q.mul_mul_outcome, Q.mul_outcome, h]

/-- The implication clauses give the required inclusion in the ring. -/
theorem inclusion (u v : V) (h : ∀ a, Q.bit a v = true → Q.bit a u = true) :
    Q.positive u * Q.positive v = Q.positive v := by
  apply Q.and_eq
  intro a
  cases hv : Q.bit a v
  · simp
  · simp [h a hv]

/-- A disjoint Boolean union gives an additive equation for the named projections. -/
theorem union_eq {ι : Type*} [Fintype ι] (terms : ι → V) (v : V)
    (h : ∀ a, (∑ i, if Q.bit a (terms i) then (1 : ℕ) else 0) =
      if Q.bit a v then 1 else 0) :
    (∑ i, Q.positive (terms i)) = Q.positive v := by
  apply Q.eq_of_mul_outcome
  intro a
  have hb (w : V) :
      (if Q.bit a w then Q.outcome a else 0) =
        (if Q.bit a w then (1 : ℕ) else 0) • Q.outcome a := by
    cases Q.bit a w <;> simp
  simp only [Finset.sum_mul, Q.mul_outcome, hb, ← Finset.sum_smul, h]

/-- The involution attached to a named binary projection. -/
def binarySign (v : V) : R := 2 * Q.positive v - 1

theorem binarySign_mul_outcome (a : Ω) (v : V) :
    Q.binarySign v * Q.outcome a = signed (!(Q.bit a v)) (Q.outcome a) := by
  rw [binarySign, sub_mul, one_mul, mul_assoc, Q.mul_outcome]
  cases Q.bit a v <;> simp [signed, two_mul]

/-- The comparison clauses give the ordered product, with each negative outcome
contributing one minus sign. -/
theorem sign_product_eq (terms : List V) (b : Bool)
    (h : ∀ a, terms.foldr (fun v c => Bool.xor (!(Q.bit a v)) c) false = b) :
    (terms.map Q.binarySign).prod = signed b 1 := by
  have he (a : Ω) (vs : List V) :
      (vs.map Q.binarySign).prod * Q.outcome a =
        signed (vs.foldr (fun v c => Bool.xor (!(Q.bit a v)) c) false) (Q.outcome a) := by
    induction vs with
    | nil => simp [signed]
    | cons v vs ih =>
      rw [List.map_cons, List.prod_cons, List.foldr_cons, mul_assoc, ih, mul_signed,
        Q.binarySign_mul_outcome]
      cases Q.bit a v <;> cases vs.foldr (fun v c => Bool.xor (!(Q.bit a v)) c) false <;>
        simp [signed]
  apply Q.eq_of_mul_outcome
  intro a
  rw [he, h, signed_mul, one_mul]

end JointContext

/-- The projections of a joint question, including zero outcomes if needed. -/
structure SignedContext (R : Type*) [Ring R] [StarRing R] (k : ℕ) where
  outcome : Bits k → R
  sum_outcome : ∑ s, outcome s = 1
  outcome_star : ∀ s, star (outcome s) = outcome s
  outcome_mul : ∀ s t, outcome s * outcome t = if s = t then outcome s else 0

namespace SignedContext

variable [StarRing R] (Q : SignedContext R k)

/-- The involution whose eigenvalue on each outcome is its indicated bit sign. -/
def sign (i : Fin k) : R :=
  ∑ s, signed (s i) (Q.outcome s)

theorem outcome_sq (s : Bits k) : Q.outcome s * Q.outcome s = Q.outcome s := by
  simpa using Q.outcome_mul s s

theorem sign_mul_outcome (i : Fin k) (s : Bits k) :
    Q.sign i * Q.outcome s = signed (s i) (Q.outcome s) := by
  rw [sign, Finset.sum_mul, Finset.sum_eq_single s]
  · rw [signed_mul, Q.outcome_sq]
  · intro t _ hts
    rw [signed_mul, Q.outcome_mul]
    simp only [hts, ite_false]
    cases t i <;> simp [signed]
  · simp

theorem outcome_mul_sign (s : Bits k) (i : Fin k) :
    Q.outcome s * Q.sign i = signed (s i) (Q.outcome s) := by
  rw [sign, Finset.mul_sum, Finset.sum_eq_single s]
  · rw [mul_signed, Q.outcome_sq]
  · intro t _ hts
    rw [mul_signed, Q.outcome_mul]
    simp only [Ne.symm hts, ite_false]
    cases t i <;> simp [signed]
  · simp

theorem sign_star (i : Fin k) : star (Q.sign i) = Q.sign i := by
  simp only [sign, star_sum, star_signed, Q.outcome_star]

theorem sign_sq (i : Fin k) : Q.sign i * Q.sign i = 1 := by
  calc
    Q.sign i * Q.sign i = Q.sign i * (Q.sign i * ∑ s, Q.outcome s) := by
      rw [Q.sum_outcome, mul_one]
    _ = ∑ s, Q.sign i * (Q.sign i * Q.outcome s) := by simp only [Finset.mul_sum]
    _ = ∑ s, Q.outcome s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Q.sign_mul_outcome, mul_signed, Q.sign_mul_outcome, signed_signed]
    _ = 1 := Q.sum_outcome

/-- Any element with the specified left eigenvalues is supported on that outcome. -/
theorem select [Algebra ℚ R] (s : Bits k) (x : R)
    (hx : ∀ i, Q.sign i * x = signed (s i) x) : Q.outcome s * x = x := by
  have hzero (t : Bits k) (hts : t ≠ s) : Q.outcome t * x = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ s i := by
      by_contra! h
      exact hts (funext h)
    apply eq_zero_of_signs_ne hi
    calc
      signed (t i) (Q.outcome t * x) = Q.outcome t * (Q.sign i * x) := by
        rw [← mul_assoc, Q.outcome_mul_sign, signed_mul]
      _ = signed (s i) (Q.outcome t * x) := by rw [hx, mul_signed]
  calc
    Q.outcome s * x = ∑ t, Q.outcome t * x := by
      rw [Finset.sum_eq_single s]
      · intro t _ hts
        exact hzero t hts
      · simp
    _ = x := by rw [← Finset.sum_mul, Q.sum_outcome, one_mul]

theorem select_right [Algebra ℚ R] (s : Bits k) (x : R)
    (hx : ∀ i, x * Q.sign i = signed (s i) x) : x * Q.outcome s = x := by
  apply star_injective
  simp only [star_mul, Q.outcome_star]
  apply Q.select s
  intro i
  simpa only [star_mul, Q.sign_star, star_signed] using congrArg star (hx i)

theorem commute_outcome [Algebra ℚ R] (x : R) (hx : ∀ i, Commute (Q.sign i) x) (s : Bits k) :
    Commute (Q.outcome s) x := by
  have hleft : Q.outcome s * (x * Q.outcome s) = x * Q.outcome s := by
    apply Q.select
    intro i
    rw [← mul_assoc, (hx i).eq, mul_assoc, Q.sign_mul_outcome, mul_signed]
  have hright : Q.outcome s * x * Q.outcome s = Q.outcome s * x := by
    apply Q.select_right
    intro i
    rw [mul_assoc, ← (hx i).eq, ← mul_assoc, Q.outcome_mul_sign, signed_mul]
  show Q.outcome s * x = x * Q.outcome s
  rw [← hright, mul_assoc, hleft]

/-- A binary question determines the sign of a simultaneous question via forbidden products. -/
theorem sign_eq_of_binary (i : Fin k) (f n : R) (hpartition : f + n = 1)
    (hforbid : ∀ s, (if s i then f else n) * Q.outcome s = 0) :
    Q.sign i = 2 * f - 1 := by
  have heigen (s : Bits k) : (2 * f - 1) * Q.outcome s = signed (s i) (Q.outcome s) := by
    have hsum : f * Q.outcome s + n * Q.outcome s = Q.outcome s := by
      rw [← add_mul, hpartition, one_mul]
    cases hs : s i
    · have hneg : n * Q.outcome s = 0 := by simpa [hs] using hforbid s
      have hf : f * Q.outcome s = Q.outcome s := by simpa [hneg] using hsum
      rw [sub_mul, one_mul, mul_assoc, hf, two_mul]
      simp [signed]
    · have hf : f * Q.outcome s = 0 := by simpa [hs] using hforbid s
      rw [sub_mul, one_mul, mul_assoc, hf, mul_zero, zero_sub]
      simp [signed]
  calc
    Q.sign i = ∑ s, (2 * f - 1) * Q.outcome s := by simp only [sign, heigen]
    _ = 2 * f - 1 := by rw [← Finset.mul_sum, Q.sum_outcome, mul_one]

end SignedContext

/-- The all-positive label. -/
def zeroBits : Bits k := fun _ => false

/-- Flip the bit of a label at one coordinate. -/
def flip (i : Fin k) (s : Bits k) : Bits k := fun j => if j = i then !(s j) else s j

private theorem flip_signed (i j : Fin k) (s : Bits k) (x : R) :
    signed (flip i s j) x = signed (decide (j = i)) (signed (s j) x) := by
  by_cases hij : j = i
  · subst j
    cases hs : s i <;> simp [flip, signed, hs]
  · simp [flip, signed, hij]

private theorem bits_induction (P : Bits k → Prop) (hzero : P zeroBits)
    (hflip : ∀ i s, P s → P (flip i s)) (s : Bits k) : P s := by
  classical
  let bitsOf : Finset (Fin k) → Bits k := fun a i => decide (i ∈ a)
  have hall (a : Finset (Fin k)) : P (bitsOf a) := by
    induction a using Finset.induction_on with
    | empty =>
      have he : bitsOf ∅ = zeroBits := by
        funext j
        simp [bitsOf, zeroBits]
      rwa [he]
    | @insert i a hi ih =>
      have hins : bitsOf (insert i a) = flip i (bitsOf a) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [bitsOf, flip, hi]
        · simp [bitsOf, flip, hj]
      rw [hins]
      exact hflip i _ ih
  have hs : bitsOf (Finset.univ.filter fun i => s i = true) = s := by
    funext j
    cases hj : s j <;> simp [bitsOf, hj]
  rw [← hs]
  exact hall _

namespace SignedContext

/-- An involution with the specified commutation signs transports one outcome to its flip. -/
theorem flip_outcome [Algebra ℚ R] [StarRing R] (Q : SignedContext R k) (i : Fin k) (s : Bits k) (x : R)
    (hxx : x * x = 1) (hstar : star x = x)
    (hx : ∀ j, Q.sign j * x = signed (decide (j = i)) (x * Q.sign j)) :
    Q.outcome (flip i s) = x * Q.outcome s * x := by
  have hf (t : Bits k) : Q.outcome (flip i t) * (x * Q.outcome t) = x * Q.outcome t := by
    apply Q.select
    intro j
    rw [← mul_assoc, hx, signed_mul, mul_assoc, Q.sign_mul_outcome,
      mul_signed, flip_signed]
  have hflipflip (t : Bits k) : flip i (flip i t) = t := by
    funext j
    by_cases hj : j = i <;> simp [flip, hj]
  have h₁ := hf s
  have h₂ := congrArg (fun y => x * y) (hf (flip i s))
  rw [hflipflip] at h₂
  have hleft : Q.outcome (flip i s) * (x * Q.outcome s * x) = x * Q.outcome s * x := by
    rw [← mul_assoc, h₁]
  have hright : (x * Q.outcome s * x) * Q.outcome (flip i s) = Q.outcome (flip i s) := by
    calc
      (x * Q.outcome s * x) * Q.outcome (flip i s) =
          x * (Q.outcome s * (x * Q.outcome (flip i s))) := by simp only [mul_assoc]
      _ = x * (x * Q.outcome (flip i s)) := h₂
      _ = _ := by rw [← mul_assoc, hxx, one_mul]
  calc
    Q.outcome (flip i s) = (x * Q.outcome s * x) * Q.outcome (flip i s) := hright.symm
    _ = x * Q.outcome s * x := by
      have h := congrArg star hleft
      simpa only [star_mul, Q.outcome_star, hstar, mul_assoc] using h

end SignedContext

/-- The two joint questions and the original terms of an affine row. -/
structure SignedRow (R : Type*) [Ring R] [StarRing R] (k : ℕ) where
  X : SignedContext R k
  Z : SignedContext R k
  B : Bits k → R
  cross : ∀ i j, X.sign i * Z.sign j = signed (decide (i = j)) (Z.sign j * X.sign i)
  X_B : ∀ i u, Commute (X.sign i) (B u)
  Z_B : ∀ i u, Commute (Z.sign i) (B u)

namespace SignedRow

variable [StarRing R] (row : SignedRow R k)

/-- The projection on the all-positive outcome of the X question. -/
def P : R := row.X.outcome zeroBits

/-- The projection on the X outcome flipped at the distinguished coordinate. -/
def P' (j : Fin k) : R := row.X.outcome (flip j zeroBits)

/-- The element assembled in the product and disjoint union contexts. -/
def diagonal : R := ∑ u, row.Z.outcome u * row.B u

/-- The original row, with the sign encoded by the distinguished coordinate. -/
def affine (j : Fin k) : R := ∑ u, signed (u j) (row.B u)

private theorem cross' (i j : Fin k) :
    row.Z.sign j * row.X.sign i = signed (decide (j = i)) (row.X.sign i * row.Z.sign j) := by
  rw [row.cross i j, show decide (j = i) = decide (i = j) by simp [eq_comm]]
  exact (signed_signed _ _).symm

private theorem affine_commute_Z (j i : Fin k) :
    Commute (row.Z.sign i) (row.affine j) := by
  show row.Z.sign i * row.affine j = row.affine j * row.Z.sign i
  simp only [affine, Finset.mul_sum, Finset.sum_mul, mul_signed, signed_mul, (row.Z_B i _).eq]


variable [Algebra ℚ R]

/-- The diagonal assembly is a projection whenever all original terms are projections. -/
theorem diagonal_projection (hstar : ∀ u, star (row.B u) = row.B u)
    (hsq : ∀ u, row.B u * row.B u = row.B u) :
    star row.diagonal = row.diagonal ∧ row.diagonal * row.diagonal = row.diagonal := by
  have hcomm (u v : Bits k) : row.B u * row.Z.outcome v = row.Z.outcome v * row.B u :=
    (row.Z.commute_outcome (row.B u) (fun i => row.Z_B i u) v).symm.eq
  constructor
  · simp only [diagonal, star_sum, star_mul, hstar, row.Z.outcome_star, hcomm]
  · have hproducts (u v : Bits k) :
        (row.Z.outcome u * row.B u) * (row.Z.outcome v * row.B v) =
          if u = v then row.Z.outcome u * row.B u else 0 := by
      calc
        (row.Z.outcome u * row.B u) * (row.Z.outcome v * row.B v) =
            (row.Z.outcome u * row.Z.outcome v) * (row.B u * row.B v) := by
          simp only [mul_assoc, ← mul_assoc (row.B u), hcomm]
        _ = _ := by
          by_cases h : u = v
          · subst v
            simp [row.Z.outcome_sq, hsq]
          · simp [row.Z.outcome_mul, h]
    simp only [diagonal, Finset.sum_mul, Finset.mul_sum, hproducts, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem X_flip (j : Fin k) (s : Bits k) :
    row.X.outcome (flip j s) = row.Z.sign j * row.X.outcome s * row.Z.sign j :=
  row.X.flip_outcome j s _ (row.Z.sign_sq j) (row.Z.sign_star j) (fun i => row.cross i j)

private theorem Z_flip (j : Fin k) (u : Bits k) :
    row.Z.outcome (flip j u) = row.X.sign j * row.Z.outcome u * row.X.sign j :=
  row.Z.flip_outcome j u _ (row.X.sign_sq j) (row.X.sign_star j) (fun i => row.cross' j i)

private theorem compress (u : Bits k) :
    row.P * row.Z.outcome u * row.P = row.P * row.Z.outcome zeroBits * row.P := by
  induction u using bits_induction with
  | hzero => rfl
  | hflip i u ih =>
    rw [row.Z_flip]
    calc
      row.P * (row.X.sign i * row.Z.outcome u * row.X.sign i) * row.P =
          (row.P * row.X.sign i) * row.Z.outcome u * (row.X.sign i * row.P) := by
        simp only [mul_assoc]
      _ = row.P * row.Z.outcome u * row.P := by
        simp [P, row.X.outcome_mul_sign, row.X.sign_mul_outcome, zeroBits, signed]
      _ = _ := ih

private theorem term (j : Fin k) (u : Bits k) :
    row.P * (row.Z.outcome u * row.B u) * row.P' j =
      ((row.P * row.Z.outcome zeroBits * row.P) * signed (u j) (row.B u)) *
        row.Z.sign j := by
  have hcomm : row.B u * row.P' j = row.P' j * row.B u :=
    (row.X.commute_outcome (row.B u) (fun i => row.X_B i u) (flip j zeroBits)).symm.eq
  have hPE : row.P * row.Z.outcome u * row.P' j =
      signed (u j) ((row.P * row.Z.outcome u * row.P) * row.Z.sign j) := by
    rw [P', row.X_flip j zeroBits]
    calc
      row.P * row.Z.outcome u * (row.Z.sign j * row.X.outcome zeroBits * row.Z.sign j) =
          row.P * (row.Z.outcome u * row.Z.sign j) * row.P * row.Z.sign j := by
        simp only [P, mul_assoc]
      _ = _ := by rw [row.Z.outcome_mul_sign, mul_signed, signed_mul, signed_mul]
  calc
    row.P * (row.Z.outcome u * row.B u) * row.P' j =
        (row.P * row.Z.outcome u * row.P' j) * row.B u := by simp only [mul_assoc, hcomm]
    _ = signed (u j) (((row.P * row.Z.outcome u * row.P) * row.Z.sign j) * row.B u) := by
      rw [hPE, signed_mul]
    _ = signed (u j) (((row.P * row.Z.outcome u * row.P) * row.B u) * row.Z.sign j) := by
      simp only [mul_assoc, (row.Z_B j u).eq]
    _ = _ := by rw [← signed_mul, ← mul_signed, row.compress]


private theorem pdp'_factor (j : Fin k) :
    row.P * row.diagonal * row.P' j =
      ((row.P * row.Z.outcome zeroBits * row.P) * row.affine j) * row.Z.sign j := by
  simp only [diagonal, affine, Finset.mul_sum, Finset.sum_mul, row.term]

/-- Vanishing of the tested off-diagonal block is equivalent to the original affine row. -/
theorem pdp'_eq_zero_iff_affine_eq_zero (j : Fin k) :
    row.P * row.diagonal * row.P' j = 0 ↔ row.affine j = 0 := by
  constructor
  · intro h
    rw [row.pdp'_factor] at h
    have hc : (row.P * row.Z.outcome zeroBits * row.P) * row.affine j = 0 := by
      have hh := congrArg (fun x => x * row.Z.sign j) h
      calc
        (row.P * row.Z.outcome zeroBits * row.P) * row.affine j =
            (((row.P * row.Z.outcome zeroBits * row.P) * row.affine j) *
              row.Z.sign j) * row.Z.sign j := by
          rw [mul_assoc _ (row.Z.sign j) (row.Z.sign j), row.Z.sign_sq, mul_one]
        _ = 0 := by simpa only [zero_mul] using hh
    have hp : row.P * row.affine j = 0 := by
      calc
        row.P * row.affine j = (row.P * (∑ u, row.Z.outcome u) * row.P) * row.affine j := by
          rw [row.Z.sum_outcome, mul_one, P, row.X.outcome_sq]
        _ = ∑ u, (row.P * row.Z.outcome u * row.P) * row.affine j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
        _ = 0 := by simp only [row.compress, hc, Finset.sum_const_zero]
    have hall (s : Bits k) : row.X.outcome s * row.affine j = 0 := by
      induction s using bits_induction with
      | hzero => exact hp
      | hflip i s ih =>
        rw [row.X_flip, mul_assoc, mul_assoc, (row.affine_commute_Z j i).eq,
          ← mul_assoc (row.X.outcome s), ih, zero_mul, mul_zero]
    calc
      row.affine j = (∑ s, row.X.outcome s) * row.affine j := by rw [row.X.sum_outcome, one_mul]
      _ = 0 := by simp only [Finset.sum_mul, hall, Finset.sum_const_zero]
  · intro h
    rw [row.pdp'_factor, h, mul_zero, zero_mul]

/-- The inclusion and commutation constraints for the fresh projection force the affine row. -/
theorem affine_eq_zero_of_gate (j : Fin k) (D H : R) (hD : D = row.diagonal)
    (hstar : star H = H) (hHP : H * row.P = 0) (hHP' : H * row.P' j = row.P' j)
    (hHD : Commute H D) : row.affine j = 0 := by
  have hPH : row.P * H = 0 := by
    simpa only [star_mul, P, row.X.outcome_star, hstar, star_zero] using congrArg star hHP
  apply (row.pdp'_eq_zero_iff_affine_eq_zero j).mp
  rw [← hD]
  calc
    row.P * D * row.P' j = row.P * D * (H * row.P' j) := by rw [hHP']
    _ = row.P * H * D * row.P' j := by simp only [mul_assoc, hHD.eq]
    _ = 0 := by rw [hPH, zero_mul, zero_mul]

end SignedRow
end Networks.Dove
