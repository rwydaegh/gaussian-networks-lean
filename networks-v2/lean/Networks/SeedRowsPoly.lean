import Networks.MatrixSeed

/-! Operations on the signed integer words used by the matrix row printer. -/

namespace Networks.SeedRows

open Networks.MatrixClock Networks.MatrixPrintWords

abbrev Polynomial (ι : Type*) := List (Bool × List ι)

namespace Polynomial

variable {ι : Type*}

def one : Polynomial ι := [(false, [])]

def letter (i : ι) : Polynomial ι := [(false, [i])]

def neg (p : Polynomial ι) : Polynomial ι :=
  p.map fun (b, ls) => (!b, ls)

def sub (p q : Polynomial ι) : Polynomial ι := p ++ q.neg

def mulTerm (left right : Bool × List ι) : Bool × List ι :=
  (left.1 != right.1, right.2 ++ left.2)

def mul (p q : Polynomial ι) : Polynomial ι :=
  p.flatMap fun a => q.map (mulTerm a)

section Evaluation

variable {N : ℕ} (X : ι → Mat N)

@[simp] theorem eval_one : eval X (one : Polynomial ι) = 1 := by
  simp [one, eval, signed, word]

@[simp] theorem eval_letter (i : ι) : eval X (letter i) = X i := by
  simp [letter, eval, signed, word]

theorem eval_append (p q : Polynomial ι) : eval X (p ++ q) = eval X p + eval X q := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp [eval, ih, add_assoc]

@[simp] theorem eval_neg (p : Polynomial ι) : eval X p.neg = -eval X p := by
  induction p with
  | nil => simp [neg, eval]
  | cons a p ih =>
    rcases a with ⟨b, ls⟩
    change signed (!b) (word X ls) + eval X (neg p) =
      -(signed b (word X ls) + eval X p)
    rw [ih, neg_add]
    cases b <;> simp [signed]

@[simp] theorem eval_sub (p q : Polynomial ι) : eval X (p.sub q) = eval X p - eval X q := by
  rw [sub, eval_append, eval_neg, sub_eq_add_neg]

private theorem word_append (ls rs : List ι) : word X (ls ++ rs) = word X rs * word X ls := by
  induction ls with
  | nil => simp [word]
  | cons a ls ih => simp [word, ih, mul_assoc]

private theorem signed_mulTerm (a b : Bool × List ι) :
    signed (mulTerm a b).1 (word X (mulTerm a b).2) =
      signed a.1 (word X a.2) * signed b.1 (word X b.2) := by
  rcases a with ⟨a, ls⟩
  rcases b with ⟨b, rs⟩
  cases a <;> cases b <;> simp [mulTerm, word_append, signed]

private theorem eval_map_mulTerm (a : Bool × List ι) (q : Polynomial ι) :
    eval X (q.map (mulTerm a)) = signed a.1 (word X a.2) * eval X q := by
  induction q with
  | nil => simp [eval]
  | cons b q ih =>
    rw [List.map_cons, eval, signed_mulTerm, ih, eval, mul_add]

@[simp] theorem eval_mul (p q : Polynomial ι) : eval X (p.mul q) = eval X p * eval X q := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih =>
    change eval X (q.map (mulTerm a) ++ mul p q) = _
    rw [eval_append, eval_map_mulTerm, ih, eval, add_mul]

end Evaluation

/-- This records the number of printed terms and the maximal number of letters in
one term, with all repetitions retained. -/
def Bounded (p : Polynomial ι) (terms degree : ℕ) : Prop :=
  p.length ≤ terms ∧ ∀ a ∈ p, a.2.length ≤ degree

namespace Bounded

theorem empty : Bounded ([] : Polynomial ι) 0 0 := by
  simp [Bounded]

theorem one : Bounded (Polynomial.one : Polynomial ι) 1 0 := by
  simp [Bounded, Polynomial.one]

theorem letter (i : ι) : Bounded (Polynomial.letter i) 1 1 := by
  simp [Bounded, Polynomial.letter]

theorem mono {p : Polynomial ι} {t d t' d' : ℕ}
    (h : Bounded p t d) (ht : t ≤ t') (hd : d ≤ d') : Bounded p t' d' :=
  ⟨h.1.trans ht, fun a ha => (h.2 a ha).trans hd⟩

theorem append {p q : Polynomial ι} {t u d : ℕ}
    (hp : Bounded p t d) (hq : Bounded q u d) : Bounded (p ++ q) (t + u) d := by
  refine ⟨by simpa using Nat.add_le_add hp.1 hq.1, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hp.2 a ha
  · exact hq.2 a ha

theorem neg {p : Polynomial ι} {t d : ℕ} (hp : Bounded p t d) : Bounded p.neg t d := by
  refine ⟨by simpa [Polynomial.neg] using hp.1, ?_⟩
  intro a ha
  rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
  exact hp.2 b hb

theorem sub {p q : Polynomial ι} {t u d : ℕ}
    (hp : Bounded p t d) (hq : Bounded q u d) : Bounded (p.sub q) (t + u) d :=
  hp.append hq.neg

private theorem length_mul (p q : Polynomial ι) :
    (p.mul q).length = p.length * q.length := by
  induction p with
  | nil => simp [Polynomial.mul]
  | cons a p ih =>
    change (q.map (mulTerm a) ++ mul p q).length = _
    simp [ih, Nat.add_mul, Nat.add_comm]

theorem mul {p q : Polynomial ι} {t u d e : ℕ}
    (hp : Bounded p t d) (hq : Bounded q u e) : Bounded (p.mul q) (t * u) (d + e) := by
  refine ⟨by rw [length_mul]; exact Nat.mul_le_mul hp.1 hq.1, ?_⟩
  intro c hc
  rcases List.mem_flatMap.mp hc with ⟨a, ha, hc⟩
  rcases List.mem_map.mp hc with ⟨b, hb, rfl⟩
  simpa [mulTerm, Nat.add_comm] using Nat.add_le_add (hp.2 a ha) (hq.2 b hb)

theorem letters_le {p : Polynomial ι} {t d : ℕ} (h : Bounded p t d) : letters p ≤ t * d := by
  suffices letters p ≤ p.length * d from this.trans (Nat.mul_le_mul_right d h.1)
  have length_le := h.2
  clear h
  induction p with
  | nil => simp [letters]
  | cons a p ih =>
    have hp : letters p ≤ p.length * d := ih (fun b hb => length_le b (List.mem_cons_of_mem _ hb))
    have ha := length_le a (List.mem_cons_self ..)
    simpa [letters, Nat.add_mul, Nat.add_comm] using Nat.add_le_add ha hp

end Bounded
end Polynomial
end Networks.SeedRows
