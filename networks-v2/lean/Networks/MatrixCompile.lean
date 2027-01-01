import Networks.MatrixSyntax
import Mathlib.Analysis.SpecificLimits.Normed

/-! A finite counter program initializes its input by counting the doublings
of the level eigenvalue. Its ordinary integer counters are stored in units
of the clock increment. -/

namespace Networks.MatrixCompile

open Networks.MatrixProgram
open Networks.MatrixClock (dyadic dyadic_succ dyadic_mul_pow dyadic_le_one dyadic_pos)
open Networks.MatrixMachine.History (increment)
open scoped Matrix

variable {Q κ ι : Type}

/-- Zero tests either branch without changing the counter, or decrement the
positive counter before taking the nonzero branch. -/
inductive Instruction (Q κ ι : Type) where
  | emit (op : Op ι) (next : Q)
  | inc (reg : κ) (next : Q)
  | testDec (reg : κ) (zero positive : Q)

namespace Instruction

def test : Instruction Q κ ι → Option κ
  | .testDec i _ _ => some i
  | _ => none

def next : Instruction Q κ ι → Bool → Q
  | .emit _ q, _ => q
  | .inc _ q, _ => q
  | .testDec _ q0 q1, b => if b then q0 else q1

def output : Instruction Q κ ι → Op ι
  | .emit op _ => op
  | _ => .idle

def delta [DecidableEq κ] : Instruction Q κ ι → Bool → κ → ℤ
  | .inc j _, _, i => if i = j then 1 else 0
  | .testDec j _ _, false, i => if i = j then -1 else 0
  | _, _, _ => 0

def branch (op : Instruction Q κ ι) (v : κ → ℕ) : Bool :=
  match op.test with
  | none => false
  | some i => decide (v i = 0)

private theorem update_nonneg [DecidableEq κ] (op : Instruction Q κ ι)
    (v : κ → ℕ) (i : κ) : 0 ≤ (v i : ℤ) + op.delta (op.branch v) i := by
  cases op with
  | emit => simp [delta]
  | inc j =>
    by_cases h : i = j
    · simp [delta, h]
      omega
    · simp [delta, h]
  | testDec j =>
    by_cases h : i = j
    · subst j
      by_cases hz : v i = 0
      · simp [delta, branch, test, hz]
      · simp [delta, branch, test, hz]
        omega
    · by_cases hz : v j = 0 <;> simp [delta, branch, test, h, hz]

end Instruction

structure CounterProgram (Q κ ι : Type) where
  init : Q
  input : κ
  instruction : Q → Instruction Q κ ι

structure Configuration (Q κ : Type) where
  state : Q
  value : κ → ℕ

namespace CounterProgram

variable [DecidableEq κ] (p : CounterProgram Q κ ι)

def inputValue (n : ℕ) (i : κ) : ℕ := if i = p.input then n else 0

def initial (n : ℕ) : Configuration Q κ := ⟨p.init, p.inputValue n⟩

def step (c : Configuration Q κ) : Configuration Q κ :=
  let op := p.instruction c.state
  let b := op.branch c.value
  ⟨op.next b, fun i => Int.toNat ((c.value i : ℤ) + op.delta b i)⟩

def run (p : CounterProgram Q κ ι) (n : ℕ) : ℕ → Configuration Q κ
  | 0 => p.initial n
  | t + 1 => p.step (run p n t)

def output (n t : ℕ) : Op ι := (p.instruction (p.run n t).state).output

private theorem update_real (c : Configuration Q κ) (i : κ) :
    ((p.step c).value i : ℝ) = (c.value i : ℝ) +
      ((p.instruction c.state).delta ((p.instruction c.state).branch c.value) i : ℝ) := by
  change (↑(Int.toNat _) : ℝ) = _
  exact_mod_cast Int.toNat_of_nonneg ((p.instruction c.state).update_nonneg c.value i)

end CounterProgram

/-- The extra state and register implement the initial doubling count.
The auxiliary register is one minus the variable being doubled. -/
def CounterProgram.fixed [DecidableEq κ] (p : CounterProgram Q κ ι) (L : ℕ) :
    Fixed (Option Q) ι (Option κ) where
  init := none
  initial
    | none => (1, -(L : ℚ))
    | some _ => (0, 0)
  test
    | none => some none
    | some q => (p.instruction q).test.map some
  next
    | none, b => if b then some p.init else none
    | some q, b => some ((p.instruction q).next b)
  output
    | none, _ => .idle
    | some q, _ => (p.instruction q).output
  slope
    | none, false, none => 2
    | _, _, _ => 1
  offset
    | none, false, none => (-1, 0)
    | none, false, some i => (0, if i = p.input then 1 else 0)
    | some q, b, some i => (0, (p.instruction q).delta b i)
    | _, _, _ => (0, 0)

def period (L n : ℕ) : ℕ := L * 2 ^ n

private theorem two_pow_le_period {L : ℕ} (hL : 0 < L) (n : ℕ) :
    2 ^ n ≤ period L n := by
  unfold period
  conv_lhs => rw [← one_mul (2 ^ n)]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem period_pos {L : ℕ} (hL : 0 < L) (n : ℕ) : 0 < period L n :=
  (Nat.pow_pos (by decide : 0 < 2)).trans_le (two_pow_le_period hL n)

private theorem period_large {L : ℕ} (hL : 0 < L) (n : ℕ) : n < period L n :=
  (Nat.lt_two_pow_self (n := n)).trans_le (two_pow_le_period hL n)

private theorem increment_mul {L : ℕ} (hL : 0 < L) (n : ℕ) :
    (L : ℝ) * increment (period L n) = dyadic n := by
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  apply (mul_left_inj' (ne_of_gt hn)).mp
  rw [dyadic_mul_pow]
  unfold increment period
  push_cast
  field_simp

private theorem aux_zero_iff (n t : ℕ) (ht : t ≤ n) :
    1 - dyadic (n-t) = 0 ↔ t = n := by
  constructor
  · intro h
    by_contra hn
    have he : n-t = (n-(t+1)) + 1 := by omega
    rw [he, dyadic_succ] at h
    linarith [dyadic_le_one (n-(t+1))]
  · rintro rfl
    simp

namespace CounterProgram

variable [DecidableEq κ] (p : CounterProgram Q κ ι)

def state (n t : ℕ) : Option Q :=
  if t ≤ n then none else some (p.run n (t - (n + 1))).state

def branch (n t : ℕ) : Bool :=
  if t ≤ n then decide (t = n) else
    let c := p.run n (t - (n + 1))
    (p.instruction c.state).branch c.value

def integerValue (n t : ℕ) (i : κ) : ℕ :=
  if t ≤ n then p.inputValue t i else (p.run n (t - (n + 1))).value i

noncomputable def value (n T t : ℕ) : Option κ → ℝ
  | none => 1 - dyadic (n - t)
  | some i => (p.integerValue n t i : ℝ) * increment T

private theorem state_step (L n t : ℕ) :
    p.state n (t + 1) = (p.fixed L).next (p.state n t) (p.branch n t) := by
  by_cases hlt : t < n
  · simp [state, branch, fixed, hlt.le, Nat.succ_le_of_lt hlt, hlt.ne]
  by_cases he : t = n
  · subst t
    simp [state, branch, fixed, run, initial]
  · have hn : n < t := by omega
    have hi : t + 1 - (n + 1) = t - (n + 1) + 1 := by omega
    simp [state, branch, fixed, not_le.mpr hn, not_le.mpr (by omega : n < t+1),
      hi, run.eq_2, step]

private theorem register_update (L n T t : ℕ) (i : Option κ) :
    p.value n T (t + 1) i =
      ((p.fixed L).control T).slope (p.state n t) (p.branch n t) i *
        p.value n T t i + ((p.fixed L).control T).offset (p.state n t) (p.branch n t) i := by
  by_cases hlt : t < n
  · have hs : t + 1 ≤ n := by omega
    cases i with
    | none =>
      have he : n - t = (n - (t + 1)) + 1 := by omega
      simp only [value, Fixed.control, fixed, state, branch, hlt.le, ite_true,
        hlt.ne, decide_false, Fixed.value]
      push_cast
      rw [he, dyadic_succ]
      ring
    | some i =>
      by_cases h : i = p.input <;>
        simp [value, Fixed.control, fixed, Fixed.value, state, branch, hlt.le, hlt.ne,
          integerValue, hs, inputValue, h, Nat.cast_add, add_mul]
  by_cases ht : t = n
  · subst t
    cases i <;>
      simp [value, Fixed.control, fixed, Fixed.value, state, branch, integerValue,
        inputValue, run, initial]
  · have hn : n < t := by omega
    have hs : ¬ t+1 ≤ n := by omega
    have hi : t + 1 - (n + 1) = t - (n + 1) + 1 := by omega
    cases i with
    | none =>
      simp [value, Fixed.control, fixed, Fixed.value, state, branch,
        not_le.mpr hn, Nat.sub_eq_zero_of_le hn.le, Nat.sub_eq_zero_of_le (by omega : n ≤ t+1)]
    | some i =>
      simp only [value, Fixed.control, fixed, Fixed.value, state, branch,
        not_le.mpr hn, hs, ite_false, integerValue, hi, run.eq_2]
      rw [p.update_real]
      push_cast
      ring

private theorem correct (L n : ℕ) {T t : ℕ} (hT : 0 < T)
    (i : Option κ) (htest : (p.fixed L).test (p.state n t) = some i) :
    p.branch n t = true ↔ p.value n T t i = 0 := by
  by_cases ht : t ≤ n
  · have hi : i = none := by simpa [fixed, state, ht] using htest.symm
    subst i
    simpa [branch, ht, value] using (aux_zero_iff n t ht).symm
  · let c := p.run n (t - (n + 1))
    have hi : (p.instruction c.state).test.map some = some i := by
      simpa [state, ht, fixed, c] using htest
    cases htest' : (p.instruction c.state).test with
    | none => simp [htest'] at hi
    | some j =>
      have hij : i = some j := by simpa [htest'] using hi.symm
      subst i
      have hinc : increment T ≠ 0 := by unfold increment; positivity
      have he : p.branch n t = (p.instruction c.state).branch c.value := by
        simp [branch, ht, c]
      have hv : p.value n T t (some j) = (c.value j : ℝ) * increment T := by
        simp [value, integerValue, ht, c]
      rw [he, hv]
      simp [Instruction.branch, htest', hinc, mul_eq_zero]

/-- Every stored register is either zero or at least one clock increment. -/
theorem value_gap {L : ℕ} (hL : 0 < L) (n t : ℕ) (i : Option κ) :
    p.value n (period L n) t i = 0 ∨
      increment (period L n) ≤ p.value n (period L n) t i := by
  cases i with
  | none =>
    by_cases ht : n ≤ t
    · left
      simp [value, Nat.sub_eq_zero_of_le ht]
    · right
      have hn : 1 ≤ n := by omega
      have hpow : 2 ≤ (2 : ℕ) ^ n := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
      have hT : 2 ≤ period L n := hpow.trans (two_pow_le_period hL n)
      have hi : increment (period L n) ≤ (1/2 : ℝ) := by
        unfold increment
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by exact_mod_cast hT)
      have he : n - t = (n - (t+1)) + 1 := by omega
      rw [value, he, dyadic_succ]
      linarith [dyadic_le_one (n-(t+1))]
  | some i =>
    by_cases hz : p.integerValue n t i = 0
    · left
      simp [value, hz]
    · right
      have hm : (1 : ℝ) ≤ p.integerValue n t i := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hp : 0 ≤ increment (period L n) := by unfold increment; positivity
      simpa [value] using mul_le_mul_of_nonneg_right hm hp

/-- Integer counter bounds for the part of execution before the next reset.
This includes the idle configuration stored at the reset tick. -/
def Fits (p : CounterProgram Q κ ι) (n T : ℕ) : Prop :=
  ∀ s < T - (n + 1), ∀ i, (p.run n s).value i ≤ T

/-- The controller writes the scaled integer run after exactly n+1 idle
operations. The path itself is defined independently of resource bounds. -/
noncomputable def path (p : CounterProgram Q κ ι) {L : ℕ} (hL : 0 < L) (n : ℕ) :
    Path ((p.fixed L).control (period L n)) n (period L n) where
  state := p.state n
  bit := p.branch n
  value i t := p.value n (period L n) t i
  length := by exact_mod_cast two_pow_le_period hL n
  init := by simp [state, Fixed.control, fixed]
  initial i := by
    cases i <;>
      simp [value, Fixed.control, fixed, Fixed.value, integerValue, inputValue,
        increment_mul hL n, sub_eq_add_neg]
  correct _ _ i h := p.correct L n (period_pos hL n) i h
  gap i t _ _ := p.value_gap hL n t i
  step t _ := p.state_step L n t
  update i t _ := p.register_update L n (period L n) t i
  bound i t _ := by
    by_cases ht : t < n
    · cases i <;> simp [Fixed.control, fixed, state, branch, ht, ht.le, ht.ne]
    · by_cases he : t = n
      · subst t
        cases i <;> simp [Fixed.control, fixed, state, branch]
      · have hn : ¬ t ≤ n := by omega
        simp [Fixed.control, fixed, state, ht, hn]

theorem path_value_mem (p : CounterProgram Q κ ι) {L : ℕ} (hL : 0 < L) (n : ℕ)
    (hfit : p.Fits n (period L n)) (i : Option κ) {t : ℕ} (ht : t < period L n) :
    (p.path hL n).value i t ∈ Set.Icc (0 : ℝ) 1 := by
  cases i with
  | none =>
    have h₁ := dyadic_pos (n-t)
    have h₂ := dyadic_le_one (n-t)
    exact ⟨sub_nonneg.mpr h₂, by dsimp [path, value]; linarith⟩
  | some i =>
    have hb : p.integerValue n t i ≤ period L n := by
      by_cases htn : t ≤ n
      · simp only [integerValue, htn, ite_true, inputValue]
        split <;> omega
      · simpa [integerValue, htn] using hfit (t - (n + 1)) (by omega) i
    have hp : 0 < (period L n : ℝ) := by exact_mod_cast period_pos hL n
    change 0 ≤ (p.integerValue n t i : ℝ) * increment (period L n) ∧ _
    refine ⟨by unfold increment; positivity, ?_⟩
    change (p.integerValue n t i : ℝ) * (period L n : ℝ)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one hp]
    exact_mod_cast hb

theorem path_value_gap (p : CounterProgram Q κ ι) {L : ℕ} (hL : 0 < L) (n : ℕ)
    (i : Option κ) (t : ℕ) :
    (p.path hL n).value i t = 0 ∨ increment (period L n) ≤ (p.path hL n).value i t :=
  p.value_gap hL n t i

theorem path_script_init {L : ℕ} (hL : 0 < L) {n t : ℕ} (ht : t ≤ n) :
    (p.path hL n).script t = .idle := by
  simp [Path.script, path, Fixed.control, fixed, state, ht]

theorem path_script_run {L : ℕ} (hL : 0 < L) (n s : ℕ) :
    (p.path hL n).script (n + 1 + s) = p.output n s := by
  have hn : ¬ n + 1 + s ≤ n := by omega
  have hs : n + 1 + s - (n + 1) = s := by omega
  simp [Path.script, path, Fixed.control, fixed, state, hn, hs, output]

private theorem tape_succ (op : ℕ → Op ι) (t : ℕ) :
    tape op (t+1) = tape op t ++ ([op t].filter Op.active) := by
  simp [tape, List.range_succ, List.filter_append, List.filter_cons, Op.active]

private theorem path_tape_init {L : ℕ} (hL : 0 < L) (n t : ℕ) (ht : t ≤ n+1) :
    tape ((p.path hL n).script) t = [.clear] := by
  induction t with
  | zero => simp [tape, Op.active]
  | succ t ih =>
    rw [tape_succ, p.path_script_init hL (by omega), ih (by omega)]
    simp [Op.active]

theorem path_tape_run {L : ℕ} (hL : 0 < L) (n s : ℕ) :
    tape ((p.path hL n).script) (n+1+s) = tape (p.output n) s := by
  induction s with
  | zero =>
    change tape ((p.path hL n).script) (n+1) = [.clear]
    exact p.path_tape_init hL n (n+1) le_rfl
  | succ s ih =>
    rw [show n+1+(s+1) = n+1+s+1 by omega, tape_succ, tape_succ, ih, p.path_script_run hL]

/-- Initial counting changes clock tick locations and leaves the active
instruction tape unchanged. -/
theorem path_emits_iff {L : ℕ} (hL : 0 < L) (n s : ℕ) (terms : List (Bool × List ι)) :
    Emits (p.path hL n).script (n+1+s) terms ↔ Emits (p.output n) s terms := by
  simp [Emits, p.path_script_run hL, p.path_tape_run hL]

theorem untested (L : ℕ) {q : Option Q} (h : (p.fixed L).test q = none) :
    (p.fixed L).next q false = (p.fixed L).next q true ∧
    (p.fixed L).output q false = (p.fixed L).output q true ∧
    (∀ i, (p.fixed L).slope q false i = (p.fixed L).slope q true i) ∧
    (∀ i, (p.fixed L).offset q false i = (p.fixed L).offset q true i) := by
  cases q with
  | none => simp [fixed] at h
  | some q =>
    cases hi : p.instruction q with
    | emit =>
      simp [fixed, hi, Instruction.next]
      intro i
      cases i <;> simp [hi, Instruction.delta]
    | inc =>
      simp [fixed, hi, Instruction.next]
      intro i
      cases i <;> simp [hi, Instruction.delta]
    | testDec => simp [fixed, hi, Instruction.test] at h

/-- This configuration idles forever, without writing or changing a counter. -/
def Stops (n s : ℕ) : Prop :=
  p.instruction (p.run n s).state = .emit .idle (p.run n s).state

private theorem idling_step (c : Configuration Q κ)
    (h : p.instruction c.state = .emit .idle c.state) : p.step c = c := by
  cases c
  simp [step, h, Instruction.next, Instruction.delta]

theorem run_eq_of_stop {n s t : ℕ} (h : p.Stops n s) (hst : s ≤ t) :
    p.run n t = p.run n s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction d with
  | zero => rfl
  | succ d ih =>
    change p.step (p.run n (s+d)) = p.run n s
    rw [ih]
    exact p.idling_step _ h

theorem output_idle_of_stop {n s t : ℕ} (h : p.Stops n s) (hst : s ≤ t) :
    p.output n t = .idle := by
  have hd : p.instruction (p.run n s).state = .emit .idle (p.run n s).state := h
  simp [output, p.run_eq_of_stop h hst, hd, Instruction.output]

private theorem step_value_le (c : Configuration Q κ) (i : κ) :
    (p.step c).value i ≤ c.value i + 1 := by
  have hd : ((p.instruction c.state).delta
      ((p.instruction c.state).branch c.value) i : ℝ) ≤ 1 := by
    generalize (p.instruction c.state).branch c.value = b
    cases b <;> cases p.instruction c.state <;> simp [Instruction.delta] <;> split <;> norm_num
  have hc : ((p.step c).value i : ℝ) ≤ (c.value i : ℝ) + 1 := by
    rw [p.update_real]
    linarith
  exact_mod_cast hc

theorem run_value_le (n s : ℕ) (i : κ) : (p.run n s).value i ≤ n+s := by
  induction s with
  | zero => simp [run, initial, inputValue]; split <;> omega
  | succ s ih =>
    exact (p.step_value_le (p.run n s) i).trans (Nat.add_le_add_right ih 1)

theorem run_value_le_of_stop {n s : ℕ} (h : p.Stops n s) (t : ℕ) (i : κ) :
    (p.run n t).value i ≤ n+s := by
  by_cases ht : s ≤ t
  · rw [p.run_eq_of_stop h ht]
    exact p.run_value_le n s i
  · exact (p.run_value_le n t i).trans (by omega)

end CounterProgram

open Filter Topology

private theorem exists_period_poly (C k : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ n, C * (n + 2)^k ≤ period L n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) (by norm_num)).comp
    (tendsto_add_atTop_nat 2)
  have hc : Tendsto (fun n : ℕ => (C : ℝ) * ((n+2 : ℝ)^k / (2 : ℝ)^n)) atTop (𝓝 0) := by
    convert h.const_mul (4 * (C : ℝ)) using 1
    · funext n
      simp [Nat.cast_add, pow_add]
      ring
    · simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  let L := C * (N+2)^k + 1
  refine ⟨L, by dsimp [L]; omega, fun n => ?_⟩
  have hL : 0 < L := by dsimp [L]; omega
  by_cases hn : N ≤ n
  · have hs : (C : ℝ) * ((n+2 : ℝ)^k / (2 : ℝ)^n) < 1 := hN n hn
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hs
    have hh : C * (n+2)^k ≤ 2^n := by exact_mod_cast hs.le
    exact hh.trans (two_pow_le_period hL n)
  · have hsmall : C * (n+2)^k ≤ C * (N+2)^k := by
      gcongr
      omega
    exact hsmall.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))

namespace CounterProgram

/-- One clock multiplier suffices when the counter program reaches an idle
loop in polynomial time. Unit updates bound all counter values, including in
the stored configuration at the reset tick. -/
theorem exists_period_for_polynomial_stop [DecidableEq κ] (p : CounterProgram Q κ ι)
    (done : ℕ → ℕ) (hstop : ∀ n, p.Stops n (done n))
    (C k : ℕ) (hpoly : ∀ n, done n ≤ C * (n + 2)^k) :
    ∃ L : ℕ, 0 < L ∧ ∀ n, n+1+done n+1 ≤ period L n ∧ p.Fits n (period L n) := by
  obtain ⟨L, hL, h⟩ := exists_period_poly (C+1) (max k 1)
  refine ⟨L, hL, fun n => ?_⟩
  have hn : n + 2 ≤ (n + 2)^max k 1 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n + 2) (le_max_right k 1)
  have hd : done n ≤ C * (n + 2)^max k 1 :=
    (hpoly n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left k 1)))
  have hb : n+1+done n+1 ≤ period L n := by
    calc
      _ = done n + (n+2) := by omega
      _ ≤ C * (n+2)^max k 1 + (n+2)^max k 1 := Nat.add_le_add hd hn
      _ = _ * (n+2)^max k 1 := by ring
      _ ≤ period L n := h n
  exact ⟨hb, fun s _ i => (p.run_value_le_of_stop (hstop n) s i).trans (by omega)⟩

end CounterProgram


end Networks.MatrixCompile

#print axioms Networks.MatrixCompile.CounterProgram.path
#print axioms Networks.MatrixCompile.CounterProgram.path_value_mem
#print axioms Networks.MatrixCompile.CounterProgram.untested
#print axioms Networks.MatrixCompile.CounterProgram.path_emits_iff
#print axioms Networks.MatrixCompile.CounterProgram.exists_period_for_polynomial_stop
