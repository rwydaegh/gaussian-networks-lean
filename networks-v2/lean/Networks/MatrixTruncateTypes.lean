import Networks.Register

/-! Base-`2^k` digit words and the corners of their closed cubes. -/

noncomputable section

namespace Networks.MatrixTruncate

open scoped BigOperators

abbrev Digit (d k : ℕ) := Fin d → Fin (2 ^ k)
abbrev Word (d k n : ℕ) := Fin n → Digit d k

variable {d k n : ℕ}

def base (k : ℕ) : ℝ := (2 : ℝ) ^ k

theorem base_pos (k : ℕ) : 0 < base k := by unfold base; positivity

@[simp] theorem base_cast (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = base k := by
  simp [base]

def prefixWord (w : Word d k (n + 1)) : Word d k n := fun i => w i.castSucc

def append (w : Word d k n) (a : Digit d k) : Word d k (n + 1) := Fin.snoc w a

def last (w : Word d k (n + 1)) : Digit d k := w (Fin.last n)

@[simp] theorem prefix_append (w : Word d k n) (a : Digit d k) :
    prefixWord (append w a) = w := by
  funext i
  simp [prefixWord, append]

@[simp] theorem last_append (w : Word d k n) (a : Digit d k) : last (append w a) = a := by
  simp [last, append]

@[simp] theorem append_prefix_last (w : Word d k (n + 1)) :
    append (prefixWord w) (last w) = w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [append, last]
  · simp [append, prefixWord]

/-- Read a nonempty word as its prefix and last digit. -/
def splitLast : Word d k (n + 1) ≃ Word d k n × Digit d k where
  toFun w := (prefixWord w, last w)
  invFun wa := append wa.1 wa.2
  left_inv := append_prefix_last
  right_inv := by rintro ⟨w, a⟩; simp

@[simp] theorem splitLast_symm_apply (w : Word d k n) (a : Digit d k) :
    splitLast.symm (w, a) = append w a := rfl

/-- Sum over words by summing first over prefixes and then over last digits. -/
theorem sum_append {M : Type*} [AddCommMonoid M] (f : Word d k (n + 1) → M) :
    (∑ w, f w) = ∑ w : Word d k n, ∑ a : Digit d k, f (append w a) := by
  rw [← Equiv.sum_comp splitLast.symm, Fintype.sum_prod_type]
  rfl

/-- Lower corner of the cube represented by a word. -/
def lower : {n : ℕ} → Word d k n → Fin d → ℝ
  | 0, _, _ => 0
  | n + 1, w, j => lower (prefixWord w) j + (base k)⁻¹ ^ (n + 1) * (last w j : ℝ)

@[simp] theorem lower_empty (w : Word d k 0) (j : Fin d) : lower w j = 0 := rfl

theorem lower_succ (w : Word d k (n + 1)) (j : Fin d) :
    lower w j = lower (prefixWord w) j + (base k)⁻¹ ^ (n + 1) * (last w j : ℝ) := rfl

@[simp] theorem lower_append (w : Word d k n) (a : Digit d k) (j : Fin d) :
    lower (append w a) j = lower w j + (base k)⁻¹ ^ (n + 1) * (a j : ℝ) := by
  rw [lower_succ, prefix_append, last_append]

/-- Membership in the closed cube, including both choices at a dyadic boundary. -/
def InCube (w : Word d k n) (p : Fin d → ℝ) : Prop :=
  ∀ j, lower w j ≤ p j ∧ p j ≤ lower w j + (base k)⁻¹ ^ n

end Networks.MatrixTruncate
