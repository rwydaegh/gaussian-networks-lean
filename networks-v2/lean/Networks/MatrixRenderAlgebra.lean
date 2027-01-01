import Networks.MatrixRenderSyntax
import Mathlib.Algebra.BigOperators.Fin

/-! Evaluation and stability of signed lists of words. -/

noncomputable section

namespace Networks.MatrixRender

open Matrix MatrixClock MatrixPrintWords
open scoped BigOperators Matrix Matrix.Norms.Frobenius

variable {ι α : Type*} {N d k : ℕ}

@[simp] theorem eval_mono (A : ι → Mat N) (w : List ι) : eval A (mono w) = word A w := by
  simp [mono, eval, signed]

@[simp] theorem eval_oneRow (A : ι → Mat N) : eval A oneRow = 1 := by
  simp [oneRow, word]

@[simp] theorem eval_atom (A : ι → Mat N) (l : ι) : eval A (atom l) = A l := by
  simp [atom, word]

@[simp] theorem eval_append (A : ι → Mat N) (p q : Row ι) : eval A (p ++ q) = eval A p + eval A q := by
  induction p with
  | nil => simp [eval]
  | cons t p ih => simp only [List.cons_append, eval, ih, add_assoc]

@[simp] theorem eval_neg (A : ι → Mat N) (p : Row ι) : eval A (neg p) = -eval A p := by
  induction p with
  | nil => simp [neg, eval]
  | cons t p ih =>
    rcases t with ⟨b, w⟩
    change eval A ((!(b), w) :: neg p) = _
    rw [eval, eval, ih, neg_add]
    cases b <;> simp [signed]

@[simp] theorem eval_sub (A : ι → Mat N) (p q : Row ι) : eval A (sub p q) = eval A p - eval A q := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_twice (A : ι → Mat N) (p : Row ι) : eval A (twice p) = (2 : ℝ) • eval A p := by
  simp [twice, two_smul]

theorem word_append (A : ι → Mat N) (w v : List ι) : word A (w ++ v) = word A v * word A w := by
  induction w with
  | nil => simp [word]
  | cons l w ih => simp only [List.cons_append, word, ih, mul_assoc]

theorem word_replicate (A : ι → Mat N) (l : ι) (i : ℕ) : word A (List.replicate i l) = A l ^ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ, word, ih, pow_succ]

private theorem eval_mul_map (A : ι → Mat N) (b : Bool) (w : List ι) (q : Row ι) :
    eval A (q.map fun (c, v) => (xor b c, v ++ w)) = signed b (word A w) * eval A q := by
  induction q with
  | nil => simp [eval]
  | cons t q ih =>
    rcases t with ⟨c, v⟩
    simp only [List.map_cons, eval, ih, mul_add, word_append]
    cases b <;> cases c <;> simp [signed]

@[simp] theorem eval_mul (A : ι → Mat N) (p q : Row ι) : eval A (mul p q) = eval A p * eval A q := by
  induction p with
  | nil => simp [mul, eval]
  | cons t p ih =>
    rcases t with ⟨b, w⟩
    change eval A ((q.map fun (c, v) => (xor b c, v ++ w)) ++ mul p q) = _
    rw [eval_append, eval_mul_map, ih, eval, add_mul]

@[simp] theorem eval_comm (A : ι → Mat N) (p q : Row ι) :
    eval A (comm p q) = eval A p * eval A q - eval A q * eval A p := by simp [comm]

theorem eval_ofFn {t : ℕ} (A : ι → Mat N) (f : Fin t → Bool × List ι) :
    eval A (List.ofFn f) = ∑ i, signed (f i).1 (word A (f i).2) := by
  induction t with
  | zero => simp [eval]
  | succ t ih => rw [List.ofFn_succ, eval, ih, Fin.sum_univ_succ]

theorem word_flatMap (A : ι → Mat N) (F : α → List ι) (w : List α) :
    word A (w.flatMap F) = word (fun a => word A (F a)) w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.flatMap_cons, word_append, ih, word]

private theorem word_transpose (A : MatrixPrinted.Symbol d k → Mat N)
    (ha : ∀ l, A (adj l) = (A l)ᵀ) (w : List (MatrixPrinted.Symbol d k)) :
    word A (w.reverse.map adj) = (word A w)ᵀ := by
  induction w with
  | nil => simp [word]
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, word_append, ih, word, transpose_mul]
    simp [word, ha]

theorem eval_transpose (A : MatrixPrinted.Symbol d k → Mat N)
    (ha : ∀ l, A (adj l) = (A l)ᵀ) (p : Row (MatrixPrinted.Symbol d k)) :
    eval A (transpose p) = (eval A p)ᵀ := by
  induction p with
  | nil => simp [transpose, eval]
  | cons t p ih =>
    rcases t with ⟨b, w⟩
    change eval A ((b, w.reverse.map adj) :: transpose p) = _
    rw [eval, eval, word_transpose A ha, transpose_add, ih]
    cases b <;> simp [signed]

private theorem word_replace_le {A B : ι → Mat N} {e : ℝ}
    (hA : ∀ a, Contraction (A a)) (hB : ∀ a, Contraction (B a))
    (he : ∀ a, ‖A a - B a‖ ≤ e) (w : List ι) :
    ‖word A w - word B w‖ ≤ (w.length : ℝ) * e := by
  induction w with
  | nil => simp [word]
  | cons a w ih =>
    have heq : word A (a :: w) - word B (a :: w) =
        (word A w - word B w) * A a + word B w * (A a - B a) := by
      simp only [word]
      noncomm_ring
    rw [heq, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add ((mul_right_le (hA a) _).trans ih)
      ((mul_left_le (contraction_word hB w) _).trans (he a)))

/-- Replacing contraction letters changes the signed row by no more than one
copy of the uniform Frobenius error per occurrence. -/
theorem eval_replace_le {A B : ι → Mat N} {e : ℝ}
    (hA : ∀ a, Contraction (A a)) (hB : ∀ a, Contraction (B a))
    (he : ∀ a, ‖A a - B a‖ ≤ e) (p : Row ι) :
    ‖eval A p - eval B p‖ ≤ (letters p : ℝ) * e := by
  induction p with
  | nil => simp [eval, letters]
  | cons t p ih =>
    rcases t with ⟨b, w⟩
    rw [eval, eval, add_sub_add_comm]
    have hs : ‖signed b (word A w) - signed b (word B w)‖ = ‖word A w - word B w‖ := by
      cases b
      · rfl
      · change ‖-word A w - -word B w‖ = _
        rw [show -word A w - -word B w = -(word A w - word B w) by abel, norm_neg]
    have hc := (norm_add_le _ _).trans (add_le_add ((le_of_eq hs).trans
      (word_replace_le hA hB he w)) ih)
    simpa only [letters, List.map_cons, List.sum_cons, Nat.cast_add, add_mul] using hc

end Networks.MatrixRender
