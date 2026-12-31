import Networks.MatrixClock

/-! Dimension-free estimates for the signed words used by the row printer.
Words are stored with the rightmost factor first, as in the printer. -/

noncomputable section

namespace Networks.MatrixPrintWords

open Networks.MatrixClock
open scoped Matrix

variable {N : ℕ} {ι : Type*}

def word (X : ι → Mat N) : List ι → Mat N
  | [] => 1
  | l :: ls => word X ls * X l

def signed (negative : Bool) (A : Mat N) : Mat N :=
  if negative then -A else A

def eval (X : ι → Mat N) : List (Bool × List ι) → Mat N
  | [] => 0
  | term :: terms => signed term.1 (word X term.2) + eval X terms

def letters (terms : List (Bool × List ι)) : ℕ :=
  (terms.map fun term => term.2.length).sum

theorem foldl_word (X : ι → Mat N) (ls : List ι) (Z : Mat N) :
    ls.foldl (fun Z l => X l * Z) Z = word X ls * Z := by
  induction ls generalizing Z with
  | nil => simp [word]
  | cons l ls ih =>
    rw [List.foldl_cons, ih, word, mul_assoc]

/-- The signed sums of the reader are scaled by the same coefficient at
each term and multiplied on the right by the initial word register. -/
theorem sum_scaled_foldl (X : ι → Mat N) (terms : List (Bool × List ι))
    (weight : ℝ) (P : Mat N) :
    ((terms.map fun term => (if term.1 then -weight else weight) •
      term.2.foldl (fun Z l => X l * Z) P).sum) = weight • (eval X terms * P) := by
  induction terms with
  | nil => simp [eval]
  | cons term terms ih =>
    rw [List.map_cons, List.sum_cons, foldl_word, ih, eval, add_mul, smul_add]
    rcases term with ⟨b, ls⟩
    cases b <;> simp [signed]

theorem contraction_word {X : ι → Mat N} (hX : ∀ l, Contraction (X l)) (ls : List ι) :
    Contraction (word X ls) := by
  induction ls with
  | nil => exact contraction_one
  | cons l ls ih => exact ih.mul (hX l)

section OperatorNorm

open scoped Matrix.Norms.L2Operator

private theorem opNorm_add (A B : Mat N) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  exact norm_add_le A B

private theorem opNorm_zero : opNorm (0 : Mat N) = 0 := by
  simp [opNorm]

private theorem opNorm_signed (b : Bool) (A : Mat N) :
    opNorm (signed b A) = opNorm A := by
  cases b <;> simp [signed, opNorm]

private theorem contraction_orthogonal {U : Mat N} (hU : Uᵀ * U = 1) : Contraction U := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hU] at h
  have h₁ : ‖(1 : Mat N)‖ ≤ 1 := contraction_one
  change ‖U‖ ≤ 1
  nlinarith [norm_nonneg U]

end OperatorNorm

open scoped Matrix.Norms.Frobenius

/-- Each signed term contributes at most one to the operator norm. -/
theorem opNorm_eval_le {X : ι → Mat N} (hX : ∀ l, Contraction (X l))
    (terms : List (Bool × List ι)) : opNorm (eval X terms) ≤ terms.length := by
  induction terms with
  | nil => exact le_of_eq (by simp [eval, opNorm_zero])
  | cons term terms ih =>
    rw [eval]
    refine (opNorm_add _ _).trans ?_
    rw [opNorm_signed, List.length_cons, Nat.cast_succ, add_comm (_ : ℝ) 1]
    exact add_le_add (contraction_word hX term.2) ih

/-- A word pays for each of its letters once in the commutator bound. -/
theorem word_commutator_le {X : ι → Mat N} {W : Mat N} {e : ℝ}
    (hX : ∀ l, Contraction (X l)) (hcomm : ∀ l, ‖X l * W - W * X l‖ ≤ e)
    (ls : List ι) : ‖word X ls * W - W * word X ls‖ ≤ ls.length * e := by
  induction ls with
  | nil => simp [word]
  | cons l ls ih =>
    have hsplit : (word X ls * X l) * W - W * (word X ls * X l) =
        word X ls * (X l * W - W * X l) + (word X ls * W - W * word X ls) * X l := by
      noncomm_ring
    rw [word, hsplit]
    have h₁ := (mul_left_le (contraction_word hX ls) _).trans (hcomm l)
    have h₂ := (mul_right_le (hX l) _).trans ih
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem norm_signed_commutator (b : Bool) (A W : Mat N) :
    ‖signed b A * W - W * signed b A‖ = ‖A * W - W * A‖ := by
  cases b
  · rfl
  · have h : (-A) * W - W * (-A) = -(A * W - W * A) := by noncomm_ring
    change ‖(-A) * W - W * (-A)‖ = _
    rw [h, norm_neg]

/-- Repeated letters and terms retain their multiplicity in this estimate. -/
theorem eval_commutator_le {X : ι → Mat N} {W : Mat N} {e : ℝ}
    (hX : ∀ l, Contraction (X l)) (hcomm : ∀ l, ‖X l * W - W * X l‖ ≤ e)
    (terms : List (Bool × List ι)) :
    ‖eval X terms * W - W * eval X terms‖ ≤ letters terms * e := by
  induction terms with
  | nil => simp [eval, letters]
  | cons term terms ih =>
    rw [eval, add_mul, mul_add, add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_signed_commutator]
    refine (add_le_add (word_commutator_le hX hcomm term.2) ih).trans ?_
    simp [letters, add_mul]

/-- For an orthogonal matrix, moving the commutator to its transpose
does not increase the Frobenius norm. -/
theorem transpose_commutator_le {U A : Mat N} (hU : Contraction U)
    (hu : U * Uᵀ = 1) (hut : Uᵀ * U = 1) :
    ‖A * Uᵀ - Uᵀ * A‖ ≤ ‖A * U - U * A‖ := by
  have h : Uᵀ * (U * A - A * U) * Uᵀ = A * Uᵀ - Uᵀ * A := by
    rw [mul_sub, sub_mul, ← mul_assoc Uᵀ U A, hut, one_mul,
      ← mul_assoc Uᵀ A U, mul_assoc (Uᵀ * A) U Uᵀ, hu, mul_one]
  rw [← h]
  exact (mul_right_le hU.transpose _).trans ((mul_left_le hU.transpose _).trans (norm_sub_rev _ _).le)

/-- Bounds using commutators with the matrix applied in the printed test. -/
theorem bounds_of_commutators {X : ι → Mat N} {W : Mat N} {e : ℝ}
    {terms : List (Bool × List ι)} {T : ℕ}
    (hX : ∀ l, Contraction (X l)) (hcomm : ∀ l, ‖X l * W - W * X l‖ ≤ e)
    (he : 0 ≤ e) (hm : terms.length ≤ T) (hn : letters terms ≤ T) :
    opNorm (eval X terms) ≤ T ∧ ‖eval X terms * W - W * eval X terms‖ ≤ T * e :=
  ⟨(opNorm_eval_le hX terms).trans (by exact_mod_cast hm),
    (eval_commutator_le hX hcomm terms).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he)⟩

/-- For an orthogonal shift it suffices to bound the commutators with that
shift. The resulting signed-row commutator is with the transpose shift. -/
theorem bounds {X : ι → Mat N} {U : Mat N} {e : ℝ}
    {terms : List (Bool × List ι)} {T : ℕ}
    (hX : ∀ l, Contraction (X l)) (hU : Contraction U)
    (hu : U * Uᵀ = 1) (hut : Uᵀ * U = 1)
    (hcomm : ∀ l, ‖X l * U - U * X l‖ ≤ e)
    (he : 0 ≤ e) (hm : terms.length ≤ T) (hn : letters terms ≤ T) :
    opNorm (eval X terms) ≤ T ∧ ‖eval X terms * Uᵀ - Uᵀ * eval X terms‖ ≤ T * e :=
  bounds_of_commutators hX (fun l => (transpose_commutator_le hU hu hut).trans (hcomm l)) he hm hn

theorem bounds_of_orthogonal {X : ι → Mat N} {U : Mat N} {e : ℝ}
    {terms : List (Bool × List ι)} {T : ℕ}
    (hX : ∀ l, Contraction (X l)) (hU : Uᵀ * U = 1)
    (hcomm : ∀ l, ‖X l * U - U * X l‖ ≤ e)
    (he : 0 ≤ e) (hm : terms.length ≤ T) (hn : letters terms ≤ T) :
    opNorm (eval X terms) ≤ T ∧ ‖eval X terms * Uᵀ - Uᵀ * eval X terms‖ ≤ T * e :=
  bounds hX (contraction_orthogonal hU) (mul_eq_one_comm.mp hU) hU hcomm he hm hn

end Networks.MatrixPrintWords

#print axioms Networks.MatrixPrintWords.sum_scaled_foldl
#print axioms Networks.MatrixPrintWords.bounds_of_orthogonal
