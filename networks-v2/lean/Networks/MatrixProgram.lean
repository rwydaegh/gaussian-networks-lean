import Networks.MatrixPrintWords
import Networks.MatrixOutput

/-! A clock trace of signed word instructions. Computation can use any number of
idle ticks. The program and its interpreter are separate from approximate
matrix register values. -/

noncomputable section
namespace Networks.MatrixProgram

open Networks.MatrixClock Networks.MatrixPrintWords
open scoped Matrix Matrix.Norms.Frobenius
variable {N T : ℕ} {ι : Type*}

inductive Op (ι : Type*) where
  | idle
  | letter (i : ι)
  | term (neg : Bool)
  | clear

namespace Op

def active : Op ι → Bool
  | .idle => false
  | _ => true

def factor (X : ι → Mat N) : Op ι → Mat N
  | .letter i => X i
  | .idle => 1
  | _ => 0

def restart : Op ι → ℝ
  | .term _ | .clear => 1
  | _ => 0

def keep : Op ι → ℝ
  | .clear => 0
  | _ => 1

def addend (T : ℕ) : Op ι → ℝ
  | .term neg => if neg then -(T : ℝ)⁻¹ else (T : ℝ)⁻¹
  | _ => 0

theorem contraction (X : ι → Mat N) (hx : ∀ i, Contraction (X i)) (o : Op ι) :
    Contraction (o.factor X) := by
  have hz : Contraction (0 : Mat N) := contraction_projection (by constructor <;> simp)
  cases o with
  | letter i => exact hx i
  | idle => exact contraction_one
  | _ => exact hz

theorem comm {X : ι → Mat N} {U : Mat N} {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ i, ‖X i * U - U * X i‖ ≤ e) (o : Op ι) :
    ‖o.factor X * U - U * o.factor X‖ ≤ e := by
  cases o with
  | letter i => exact hx i
  | _ => simpa [factor] using he

theorem restart_le (o : Op ι) : |o.restart| ≤ 1 := by cases o <;> simp [restart]
theorem keep_le (o : Op ι) : |o.keep| ≤ 1 := by cases o <;> simp [keep]
theorem addend_le (o : Op ι) (T : ℕ) : |o.addend T| ≤ (T : ℝ)⁻¹ := by
  cases o with
  | term b => cases b <;> simp [addend]
  | _ => simp [addend]

end Op

def update (T : ℕ) (X : ι → Mat N) (p : Mat N × Mat N) (o : Op ι) : Mat N × Mat N :=
  (o.restart • (1 : Mat N) + o.factor X * p.1, o.keep • p.2 + o.addend T • p.1)

def termScript (p : Bool × List ι) : List (Op ι) :=
  p.2.map Op.letter ++ [.term p.1]

def tape (op : ℕ → Op ι) (t : ℕ) : List (Op ι) :=
  (.clear :: (List.range t).map op).filter Op.active

def Emits (op : ℕ → Op ι) (t : ℕ) (terms : List (Bool × List ι)) : Prop :=
  op t = .clear ∧ ∃ before, tape op t = before ++ .clear :: terms.flatMap termScript

def ideal (T : ℕ) (X : ι → Mat N) (op : ℕ → Op ι) (t : ℕ) : Mat N × Mat N :=
  (tape op t).foldl (update T X) (1, 0)

@[simp] theorem ideal_zero (X : ι → Mat N) (op : ℕ → Op ι) :
    ideal T X op 0 = (1, 0) := by
  simp [ideal, tape, List.filter_cons, Op.active, update, Op.restart, Op.factor, Op.keep, Op.addend]

theorem ideal_succ (X : ι → Mat N) (op : ℕ → Op ι) (t : ℕ) :
    ideal T X op (t+1) = update T X (ideal T X op t) (op t) := by
  have h : tape op (t+1) = tape op t ++ ([op t].filter Op.active) := by
    simp [tape, List.range_succ, List.filter_append, List.filter_cons, Op.active]
  unfold ideal
  rw [h, List.foldl_append]
  cases op t <;> simp [List.filter_cons, Op.active, update, Op.factor, Op.restart, Op.keep, Op.addend]

private theorem eval_letters (X : ι → Mat N) (ls : List ι) (p : Mat N × Mat N) :
    (ls.map Op.letter).foldl (update T X) p = (word X ls * p.1, p.2) := by
  induction ls generalizing p with
  | nil => simp [word]
  | cons i ls ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    simp [update, word, Op.restart, Op.keep, Op.addend, Op.factor, Matrix.mul_assoc]

theorem eval_terms (X : ι → Mat N) (terms : List (Bool × List ι)) (Y : Mat N) :
    (terms.flatMap termScript).foldl (update T X) (1,Y) =
      (1, Y + (T : ℝ)⁻¹ • eval X terms) := by
  induction terms generalizing Y with
  | nil => simp [eval]
  | cons term terms ih =>
    obtain ⟨neg, ls⟩ := term
    rw [List.flatMap_cons, List.foldl_append, termScript, List.foldl_append, eval_letters]
    cases neg <;>
      simp [update, Op.restart, Op.keep, Op.addend, Op.factor, ih, eval, signed, smul_add, add_assoc]

theorem Emits.correct {op : ℕ → Op ι} {t : ℕ} {terms : List (Bool × List ι)}
    (h : Emits op t terms) (hT : 0 < T) (X : ι → Mat N) :
    eval X terms = (T : ℝ) • (ideal T X op t).2 := by
  obtain ⟨before, hb⟩ := h.2
  have ht : (T : ℝ) ≠ 0 := by positivity
  unfold ideal
  rw [hb, List.foldl_append, List.foldl_cons]
  have hr (p : Mat N × Mat N) : update T X p .clear = (1,0) := by
    simp [update, Op.restart, Op.factor, Op.keep, Op.addend]
  rw [hr, eval_terms]
  simp [smul_smul, ht]

end Networks.MatrixProgram

#print axioms Networks.MatrixProgram.Emits.correct
