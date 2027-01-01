import Capacity.Halting
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Separated rational weights encode the characteristic function of a set in
a single real. The decoding algorithm updates a rational prefix by primitive
recursion. Its only queries to the Cauchy name depend on the weight codes.
-/

noncomputable section

namespace Networks

open Capacity
open Nat.Partrec (Code)
open scoped Classical

/-- Programs in Mathlib's standard numbering, run on input zero. -/
def Halts (n : ℕ) : Prop := ((Denumerable.ofNat Code n).eval 0).Dom

theorem halts_not_computable : ¬ ComputablePred Halts := by
  intro h
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨_, hf.comp Primrec.encode.to_comp, ?_⟩
  funext c
  simpa [Halts] using congrFun he (Encodable.encode c)

/-- A fast rational Cauchy name for a real number. The computation can take
arbitrary finite time at each requested precision. -/
def IsComputableReal (x : ℝ) : Prop :=
  ∃ q : ℕ → QCode, Computable q ∧ ∀ n, |((q n).val : ℝ) - x| ≤ (1/2 : ℝ)^n

/-- The contribution of a single digit in the expansion. -/
def digit (w : ℕ → QCode) (P : ℕ → Prop) (n : ℕ) : ℝ :=
  if P n then ((w n).val : ℝ) else 0

def digitSum (w : ℕ → QCode) (P : ℕ → Prop) : ℝ := ∑' n, digit w P n

variable {w : ℕ → QCode} {P : ℕ → Prop}

section Convergence

variable (hp : ∀ n, 0 < (w n).val) (hs : ∀ n, (w (n+1)).val ≤ (w n).val / 4)

include hp in
theorem digit_nonneg (P : ℕ → Prop) (n : ℕ) : 0 ≤ digit w P n := by
  unfold digit
  split
  · exact_mod_cast (hp n).le
  · exact le_rfl

include hp hs in
private theorem digit_bound (P : ℕ → Prop) (n i : ℕ) :
    digit w P (i + n) ≤ (w n).val * (1/4 : ℝ)^i := by
  have hm : ((w (i+n)).val : ℝ) ≤ (w n).val * (1/4 : ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add, pow_succ]
      have h : ((w (i+n+1)).val : ℝ) ≤ (w (i+n)).val / 4 := by exact_mod_cast hs (i+n)
      linarith
  apply le_trans _ hm
  unfold digit
  split
  · exact le_rfl
  · exact_mod_cast (hp _).le

include hp hs in
private theorem digit_shift_summable (P : ℕ → Prop) (n : ℕ) :
    Summable (fun i => digit w P (i+n)) :=
  Summable.of_nonneg_of_le (fun i => digit_nonneg hp P (i+n)) (digit_bound hp hs P n)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
      (by norm_num)).mul_left ((w n).val : ℝ))

include hp hs in
theorem digit_summable (P : ℕ → Prop) : Summable (digit w P) := by
  simpa using digit_shift_summable hp hs P 0

include hp hs in
theorem digit_tail_le (P : ℕ → Prop) (n : ℕ) :
    (∑' i, digit w P (i + (n+1))) ≤ ((w n).val : ℝ) / 3 := by
  have h : ((w (n+1)).val : ℝ) ≤ (w n).val / 4 := by exact_mod_cast hs n
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)
  refine ((digit_shift_summable hp hs P (n+1)).tsum_le_tsum
    (digit_bound hp hs P (n+1)) (hg.mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  linarith

include hp hs in
theorem digitSum_split (P : ℕ → Prop) (n : ℕ) :
    digitSum w P = (∑ i ∈ Finset.range n, digit w P i) + digit w P n +
      ∑' i, digit w P (i + (n+1)) := by
  rw [← Finset.sum_range_succ]
  exact ((digit_summable hp hs P).sum_add_tsum_nat_add (n+1)).symm

end Convergence

namespace Decoder

/-- For a positive weight with denominator d the numerator is at least one.
The simple upper bound 6d on the requested precision avoids computing logs. -/
def precision (a : QCode) : ℕ := 6 * (a.2.2 + 1)

theorem precision_comp : Computable precision :=
  (Primrec.nat_mul.comp (Primrec.const 6)
    (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).to_comp

theorem precision_bound (a : QCode) (ha : 0 < a.val) :
    (1/2 : ℝ)^(precision a) ≤ (a.val : ℝ) / 6 := by
  have hnum : a.2.1 < a.1 := by
    have h := (div_pos_iff_of_pos_right (by positivity : 0 < (a.2.2 : ℚ) + 1)).mp ha
    exact_mod_cast sub_pos.mp h
  have hn : (a.2.1 : ℝ) + 1 ≤ a.1 := by exact_mod_cast hnum
  have hd : (6 : ℝ) * (a.2.2 + 1) ≤ 2 ^ precision a := by
    exact_mod_cast (Nat.lt_two_pow_self (n := precision a)).le
  rw [one_div, inv_pow, ← one_div, QCode.val]
  push_cast
  rw [div_right_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) ≤ a.1 - a.2.1 by linarith) (by positivity : 0 ≤ (2 : ℝ)^precision a)
  linarith

/-- Compare the current approximation to the prefix plus two thirds of the weight. -/
def test (w q : ℕ → QCode) (n : ℕ) (s : QCode) : Bool :=
  decide ((QCode.add s (QCode.mul (2, 0, 2) (w n))).val < (q (precision (w n))).val)

theorem test_comp {q : ℕ → QCode} (hw : Computable w) (hq : Computable q) :
    Computable₂ (test w q) := by
  have hw' : Computable (fun p : ℕ × QCode => w p.1) := hw.comp Computable.fst
  exact QCode.lt_comp.comp
    (QCode.add_comp.comp Computable.snd
      (QCode.mul_comp.comp (Computable.const (2, 0, 2)) hw'))
    (hq.comp (precision_comp.comp hw'))

def step (w q : ℕ → QCode) (p : ℕ × QCode) : QCode :=
  cond (test w q p.1 p.2) (QCode.add p.2 (w p.1)) p.2

def subtotal (w q : ℕ → QCode) (n : ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (0, 0, 0) (fun i s => step w q (i,s)) n

theorem subtotal_comp {q : ℕ → QCode} (hw : Computable w) (hq : Computable q) :
    Computable (subtotal w q) := by
  have ht : Computable (step w q) := Computable.cond (test_comp hw hq)
    (QCode.add_comp.comp Computable.snd (hw.comp Computable.fst)) Computable.snd
  exact Computable.nat_rec (h := fun _ p => step w q p) Computable.id
    (Computable.const (0, 0, 0)) (ht.comp Computable.snd).to₂

variable {q : ℕ → QCode} (hp : ∀ n, 0 < (w n).val)
  (hs : ∀ n, (w (n+1)).val ≤ (w n).val / 4)
  (ha : ∀ n, |((q n).val : ℝ) - digitSum w P| ≤ (1/2 : ℝ)^n)

include hp hs ha

/-- With the correct prefix, the two possible digits lie on opposite sides
of the threshold, even after the error of the rational approximation. -/
theorem test_correct (n : ℕ) (s : QCode)
    (hprev : (s.val : ℝ) = ∑ i ∈ Finset.range n, digit w P i) :
    test w q n s = true ↔ P n := by
  have hw : (0 : ℝ) < (w n).val := by exact_mod_cast hp n
  have ha' := abs_le.mp ((ha (precision (w n))).trans (precision_bound _ (hp n)))
  have ht := digit_tail_le hp hs P n
  have ht' : 0 ≤ ∑' i, digit w P (i + (n+1)) :=
    tsum_nonneg fun _ => digit_nonneg hp P _
  have hx := digitSum_split hp hs P n
  rw [← hprev] at hx
  rw [test, decide_eq_true_eq, QCode.val_add, QCode.val_mul, ← Rat.cast_lt (K := ℝ)]
  have he : (QCode.val (2, 0, 2) : ℝ) = 2/3 := by norm_num [QCode.val]
  rw [Rat.cast_add, Rat.cast_mul, he]
  constructor
  · intro h
    by_contra hn
    rw [digit, ite_eq_right hn] at hx
    linarith
  · intro hn
    rw [digit, ite_eq_left hn] at hx
    linarith

theorem subtotal_correct (n : ℕ) :
    ((subtotal w q n).val : ℝ) = ∑ i ∈ Finset.range n, digit w P i := by
  induction n with
  | zero => simp [subtotal, QCode.val]
  | succ n ih =>
    change ((step w q (n, subtotal w q n)).val : ℝ) = _
    rw [Finset.sum_range_succ, ← ih]
    have ht := test_correct hp hs ha n _ ih
    by_cases h : P n
    · simp [step, ht.mpr h, digit, h]
    · have h' := Bool.eq_false_iff.mpr (mt ht.mp h)
      simp [step, h', digit, h]

end Decoder

/-- A computable name of the weighted sum decides membership in the set. -/
theorem computablePred_of_digitSum (hw : Computable w) (hp : ∀ n, 0 < (w n).val)
    (hs : ∀ n, (w (n+1)).val ≤ (w n).val / 4)
    (hx : IsComputableReal (digitSum w P)) : ComputablePred P := by
  obtain ⟨q, hq, ha⟩ := hx
  refine ComputablePred.computable_iff.mpr ⟨_,
    (Decoder.test_comp hw hq).comp Computable.id (Decoder.subtotal_comp hw hq), ?_⟩
  funext n
  exact propext (Decoder.test_correct hp hs ha n _ (Decoder.subtotal_correct hp hs ha n)).symm

/-- For each fixed computable sequence of positive rational weights separated
by a factor of four, the weighted halting sum is a noncomputable real. -/
theorem haltingSum_not_computable (hw : Computable w) (hp : ∀ n, 0 < (w n).val)
    (hs : ∀ n, (w (n+1)).val ≤ (w n).val / 4) :
    ¬ IsComputableReal (digitSum w Halts) :=
  fun hx => halts_not_computable (computablePred_of_digitSum hw hp hs hx)

end Networks
#print axioms Networks.haltingSum_not_computable
