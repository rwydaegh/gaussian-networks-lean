import Networks.MatrixMachineCycle

/-! The retained history for one cycle of the finite matrix clock. Time zero
is the first tick after the reset. The history estimate is derived from the
clock, state and counter equations on the level. -/

noncomputable section

namespace Networks.MatrixMachine.History

open Networks.MatrixClock
open Networks.MatrixMachine.Cycle
open Matrix
open scoped Matrix.Norms.Frobenius

def increment (T : ℕ) : ℝ := (T : ℝ)⁻¹

/-- The matrices along the intended trace on a single level. `startFlag`
is the clock flag at the tick just before the reset. At each subsequent tick
`state` is the projection for the intended program state. -/
structure Trace (N : ℕ) (ι : Type*) where
  startFlag : Mat N
  startClock : Mat N
  clock : ℕ → Mat N
  flag : ℕ → Mat N
  state : ℕ → Mat N
  counter : ι → ℕ → Mat N
  zeroFlag : ι → ℕ → Mat N
  slack : ι → ℕ → Mat N
  test : ℕ → Option ι
  value : ι → ℕ → ℝ
  slope : ι → ℕ → ℝ
  offset : ι → ℕ → ℝ

namespace Trace

variable {N : ℕ} {ι : Type*}

def branch (r : Trace N ι) (t : ℕ) : Mat N :=
  match r.test t with
  | none => 1
  | some i => if r.value i t = 0 then r.zeroFlag i t else 1 - r.zeroFlag i t

def transition (r : Trace N ι) (t : ℕ) : Mat N := (1 - r.flag t) * r.state t * r.branch t

def history (r : Trace N ι) : ℕ → Mat N
  | 0 => r.startFlag
  | t + 1 => r.transition t * r.history t

/-- Translated equations on a level. The counter updates are tested on precisely
the same right factor used to propagate the retained history. Each commutator
assumption is for one tested projection. -/
structure Rows (r : Trace N ι) (n T : ℕ) (e : ℝ) : Prop where
  length : 2 ^ n ≤ (T : ℝ)
  nonneg : 0 ≤ e
  start_project : Capacity.Edge.IsProjection r.startFlag
  flag_project : ∀ t, Capacity.Edge.IsProjection (r.flag t)
  state_project : ∀ t, Capacity.Edge.IsProjection (r.state t)
  zero_project : ∀ i t, Capacity.Edge.IsProjection (r.zeroFlag i t)
  slack_pos : ∀ i t, (r.slack i t).PosSemidef
  start_clock_flag : ‖(r.startClock - (1 - increment T) • (1 : Mat N)) * r.startFlag‖ ≤ e
  start_clock_update : ‖r.clock 0 - r.startClock - increment T • (1 : Mat N) + r.startFlag‖ ≤ e
  clock_flag : ∀ t < T - 1, ‖(r.clock t - (1 - increment T) • (1 : Mat N)) * r.flag t‖ ≤ e
  clock_update : ∀ t < T - 1, ‖r.clock (t + 1) - r.clock t - increment T • (1 : Mat N) + r.flag t‖ ≤ e
  initial_state : ‖(1 - r.state 0) * r.startFlag‖ ≤ e
  next_state : ∀ t < T - 1, ‖(1 - r.state (t + 1)) * r.transition t‖ ≤ e
  counter_initial : ∀ i, ‖(r.counter i 0 - r.value i 0 • (1 : Mat N)) * r.startFlag‖ ≤ e
  counter_update : ∀ i t, t < T - 1 →
    ‖(r.counter i (t + 1) - r.slope i t • r.counter i t - r.offset i t • (1 : Mat N)) *
      r.transition t‖ ≤ e
  value_update : ∀ i t, t < T - 1 → r.value i (t + 1) = r.slope i t * r.value i t + r.offset i t
  slope_bound : ∀ i t, t < T - 1 → |r.slope i t| ≤ if t < n then 2 else 1
  zero_test : ∀ i t, t < T - 1 → ‖r.counter i t * r.zeroFlag i t‖ ≤ e
  positive_test : ∀ i t, t < T - 1 →
    ‖(r.counter i t - increment T • (1 : Mat N) - r.slack i t) * (1 - r.zeroFlag i t)‖ ≤ e
  gap : ∀ i t, t < T - 1 → r.test t = some i → r.value i t = 0 ∨ increment T ≤ r.value i t
  counter_comm_flag : ∀ i t, t < T - 1 → ‖r.counter i t * r.flag t - r.flag t * r.counter i t‖ ≤ e
  counter_comm_state : ∀ i t, t < T - 1 → ‖r.counter i t * r.state t - r.state t * r.counter i t‖ ≤ e
  counter_comm_zero : ∀ i j t, t < T - 1 →
    ‖r.counter i t * r.zeroFlag j t - r.zeroFlag j t * r.counter i t‖ ≤ e
  clock_comm_flag : ∀ t < T - 1, ‖r.clock t * r.flag t - r.flag t * r.clock t‖ ≤ e
  clock_comm_state : ∀ t < T - 1, ‖r.clock t * r.state t - r.state t * r.clock t‖ ≤ e
  clock_comm_zero : ∀ j t, t < T - 1 → ‖r.clock t * r.zeroFlag j t - r.zeroFlag j t * r.clock t‖ ≤ e

variable {r : Trace N ι} {n T : ℕ} {e : ℝ}

private theorem length_ge_one (h : r.Rows n T e) : (1 : ℝ) ≤ T :=
  (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans h.length

private theorem length_pos (h : r.Rows n T e) : (0 : ℝ) < T :=
  zero_lt_one.trans_le (length_ge_one h)

private theorem increment_pos (h : r.Rows n T e) : 0 < increment T := inv_pos.mpr (length_pos h)

private theorem branch_contract (h : r.Rows n T e) (t : ℕ) : Contraction (r.branch t) := by
  cases ht : r.test t with
  | none => simpa [branch, ht] using (contraction_one (N := N))
  | some i =>
    by_cases hz : r.value i t = 0
    · simpa [branch, ht, hz] using contraction_projection (h.zero_project i t)
    · simpa [branch, ht, hz] using contraction_complement (h.zero_project i t)

private theorem transition_contract (h : r.Rows n T e) (t : ℕ) : Contraction (r.transition t) :=
  ((contraction_complement (h.flag_project t)).mul (contraction_projection (h.state_project t))).mul
    ((branch_contract h t))

theorem history_contract (h : r.Rows n T e) (t : ℕ) : Contraction (r.history t) := by
  induction t with
  | zero => exact contraction_projection h.start_project
  | succ t ih => exact ((transition_contract h t)).mul ih

private theorem commutator_complement (X P : Mat N) :
    ‖X * (1 - P) - (1 - P) * X‖ = ‖X * P - P * X‖ := by
  rw [show X * (1 - P) - (1 - P) * X = -(X * P - P * X) by
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel, norm_neg]

private theorem commutator_mul_le {X A B : Mat N} (hA : Contraction A) (hB : Contraction B) :
    ‖X * (A * B) - (A * B) * X‖ ≤ ‖X * A - A * X‖ + ‖X * B - B * X‖ := by
  have heq : X * (A * B) - (A * B) * X = (X * A - A * X) * B + A * (X * B - B * X) := by
    simp only [sub_mul, mul_sub, Matrix.mul_assoc]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (mul_right_le hB _) (mul_left_le hA _))

private theorem branch_commutator_le (h : r.Rows n T e) (t : ℕ) (X : Mat N)
    (hc : ∀ j, ‖X * r.zeroFlag j t - r.zeroFlag j t * X‖ ≤ e) :
    ‖X * r.branch t - r.branch t * X‖ ≤ e := by
  cases ht : r.test t with
  | none => simpa [branch, ht] using h.nonneg
  | some i =>
    by_cases hz : r.value i t = 0
    · simpa [branch, ht, hz] using hc i
    · simpa [branch, ht, hz, commutator_complement] using hc i

private theorem transition_commutator_le (h : r.Rows n T e) (t : ℕ) (X : Mat N)
    (hflag : ‖X * r.flag t - r.flag t * X‖ ≤ e)
    (hstate : ‖X * r.state t - r.state t * X‖ ≤ e)
    (hzero : ∀ j, ‖X * r.zeroFlag j t - r.zeroFlag j t * X‖ ≤ e) :
    ‖X * r.transition t - r.transition t * X‖ ≤ 3 * e := by
  have hf := contraction_complement (h.flag_project t)
  have hs := contraction_projection (h.state_project t)
  have h₁ := commutator_mul_le (X := X) (hf.mul hs) ((branch_contract h t))
  have h₂ := commutator_mul_le (X := X) hf hs
  rw [commutator_complement] at h₂
  have h₃ := branch_commutator_le h t X hzero
  unfold transition
  linarith

private theorem flag_transition_zero (h : r.Rows n T e) (t : ℕ) :
    r.flag t * r.transition t = 0 := by
  have hp : r.flag t * (1 - r.flag t) = 0 := by
    simp only [mul_sub, mul_one, (h.flag_project t).2, sub_self]
  rw [transition, ← Matrix.mul_assoc (r.flag t), ← Matrix.mul_assoc (r.flag t), hp, zero_mul, zero_mul]

private theorem state_error (h : r.Rows n T e) {t : ℕ} (ht : t ≤ T - 1) :
    ‖(1 - r.state t) * r.history t‖ ≤ e := by
  cases t with
  | zero => exact h.initial_state
  | succ t =>
    rw [history, ← Matrix.mul_assoc]
    exact (mul_right_le (history_contract h t) _).trans (h.next_state t (by omega))

private theorem register_cycle_error (h : r.Rows n T e) {d : ℕ → ℝ}
    (hinit : d 0 ≤ 7 * e)
    (hstep : ∀ t < T - 1, d (t + 1) ≤ (if t < n then 2 else 1) * d t + 7 * e)
    {t : ℕ} (ht : t ≤ T - 1) : d t ≤ 7 * (T : ℝ) * ((T : ℝ) + 1) * e := by
  have he := h.nonneg
  have h₁ := register_error n (T - 1) (show 0 ≤ 7 * e by positivity) hinit hstep t ht
  have hpow : (2 : ℝ) ^ min t n ≤ T :=
    (pow_le_pow_right₀ (by norm_num) (Nat.min_le_right t n)).trans h.length
  have htT : (t : ℝ) ≤ T := by exact_mod_cast (show t ≤ T by omega)
  have h₂ := mul_le_mul hpow (add_le_add htT (le_refl (1 : ℝ))) (by positivity)
    (zero_le_one.trans (length_ge_one h))
  calc
    d t ≤ 2 ^ min t n * ((t : ℝ) + 1) * (7 * e) := h₁
    _ ≤ (T : ℝ) * ((T : ℝ) + 1) * (7 * e) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by ring

private theorem counter_error (h : r.Rows n T e) (i : ι) {t : ℕ} (ht : t ≤ T - 1) :
    ‖(r.counter i t - r.value i t • (1 : Mat N)) * r.history t‖ ≤ 7 * (T : ℝ) * ((T : ℝ) + 1) * e := by
  let d t := ‖(r.counter i t - r.value i t • (1 : Mat N)) * r.history t‖
  have h0 : d 0 ≤ e := h.counter_initial i
  apply register_cycle_error h (d := d) (h0.trans (by linarith [h.nonneg])) _ ht
  intro j hj
  have hcomm := transition_commutator_le h j (r.counter i j)
    (h.counter_comm_flag i j hj) (h.counter_comm_state i j hj) (fun k => h.counter_comm_zero i k j hj)
  have hu : d (j + 1) ≤ |r.slope i j| * d j + e + |r.slope i j| * (3 * e) :=
    affine_on_history (h.value_update i j hj) (transition_contract h j) (history_contract h j)
      (h.counter_update i j hj) hcomm
  have hu₁ := mul_le_mul_of_nonneg_right (h.slope_bound i j hj) (norm_nonneg ((r.counter i j -
    r.value i j • (1 : Mat N)) * r.history j))
  have hmax : |r.slope i j| ≤ 2 := (h.slope_bound i j hj).trans (by split <;> norm_num)
  have hu₂ := mul_le_mul_of_nonneg_right hmax (show 0 ≤ 3 * e by linarith [h.nonneg])
  change |r.slope i j| * d j ≤ (if j < n then 2 else 1) * d j at hu₁
  linarith only [hu, hu₁, hu₂]

private theorem clock_initial_error (h : r.Rows n T e) : ‖r.clock 0 * r.startFlag‖ ≤ 2 * e := by
  let F := r.clock 0 - r.startClock - increment T • (1 : Mat N) + r.startFlag
  have heq : r.clock 0 * r.startFlag = F * r.startFlag +
      (r.startClock - (1 - increment T) • (1 : Mat N)) * r.startFlag := by
    simp only [F, sub_mul, add_mul, smul_mul_assoc, one_mul, h.start_project.2]
    module
  rw [heq]
  have hf := (mul_right_le (contraction_projection h.start_project) F).trans h.start_clock_update
  have ht := (norm_add_le _ _).trans (add_le_add hf h.start_clock_flag)
  linarith

private theorem clock_error (h : r.Rows n T e) {t : ℕ} (ht : t ≤ T - 1) :
    ‖(r.clock t - ((t : ℝ) * increment T) • (1 : Mat N)) * r.history t‖ ≤
      7 * (T : ℝ) * ((T : ℝ) + 1) * e := by
  let d t := ‖(r.clock t - ((t : ℝ) * increment T) • (1 : Mat N)) * r.history t‖
  have h0 : d 0 ≤ 2 * e := by simpa [d, history] using clock_initial_error h
  apply register_cycle_error h (d := d) (h0.trans (by linarith [h.nonneg])) _ ht
  intro j hj
  have hu : ‖(r.clock (j + 1) - (1 : ℝ) • r.clock j - increment T • (1 : Mat N)) * r.transition j‖ ≤ e := by
    rw [one_smul, show (r.clock (j + 1) - r.clock j - increment T • (1 : Mat N)) * r.transition j =
      (r.clock (j + 1) - r.clock j - increment T • (1 : Mat N) + r.flag j) * r.transition j by
        simp only [add_mul, flag_transition_zero h j, add_zero]]
    exact (mul_right_le (transition_contract h j) _).trans (h.clock_update j hj)
  have hv : ((j + 1 : ℕ) : ℝ) * increment T = 1 * ((j : ℝ) * increment T) + increment T := by
    rw [Nat.cast_succ]
    ring
  have hcomm := transition_commutator_le h j (r.clock j) (h.clock_comm_flag j hj)
    (h.clock_comm_state j hj) (fun k => h.clock_comm_zero k j hj)
  have ha := affine_on_history hv (transition_contract h j) (history_contract h j) hu hcomm
  have hb : d (j + 1) ≤ d j + e + 3 * e := by simpa only [abs_one, one_mul, d, history] using ha
  have hd : 0 ≤ d j := norm_nonneg _
  by_cases hn : j < n <;> simp only [hn, ite_true, ite_false] <;> linarith [h.nonneg]

private theorem length_mul_increment (h : r.Rows n T e) : (T : ℝ) * increment T = 1 :=
  mul_inv_cancel₀ (length_pos h).ne'

private theorem apply_gap (h : r.Rows n T e) {v d x : ℝ}
    (hx : 0 ≤ x) (hgap : increment T ≤ v) (hd : v * x ≤ d) : x ≤ (T : ℝ) * d := by
  have hle := (mul_le_mul_of_nonneg_right hgap hx).trans hd
  have ht := mul_le_mul_of_nonneg_left hle (length_pos h).le
  simpa only [← mul_assoc, length_mul_increment h, one_mul] using ht

private theorem complement_discard (P X : Mat N) : ‖(1 - P) * X - X‖ = ‖P * X‖ := by
  rw [show (1 - P) * X - X = -(P * X) by simp only [sub_mul, one_mul]; abel, norm_neg]

private theorem projection_discard (P X : Mat N) : ‖P * X - X‖ = ‖(1 - P) * X‖ := by
  rw [show P * X - X = -((1 - P) * X) by simp only [sub_mul, one_mul]; abel, norm_neg]

private theorem clock_gap (h : r.Rows n T e) {t : ℕ} (ht : t < T - 1) :
    increment T ≤ |(t : ℝ) * increment T - (1 - increment T)| := by
  have hstep : (t : ℝ) + 2 ≤ T := by exact_mod_cast (show t + 2 ≤ T by omega)
  have hm := mul_le_mul_of_nonneg_right hstep (increment_pos h).le
  rw [length_mul_increment h] at hm
  have hg := neg_le_abs ((t : ℝ) * increment T - (1 - increment T))
  linarith

private theorem clock_discard (h : r.Rows n T e) {t : ℕ} (ht : t < T - 1) :
    ‖(1 - r.flag t) * r.history t - r.history t‖ ≤
      (T : ℝ) * (7 * (T : ℝ) * ((T : ℝ) + 1) * e + 2 * e) := by
  rw [complement_discard]
  have hc := clock_test (v := (t : ℝ) * increment T) (contraction_projection (h.flag_project t))
    (history_contract h t) (h.clock_flag t ht) (h.clock_comm_flag t ht)
  have hd := apply_gap h (norm_nonneg _) (clock_gap h ht) hc
  refine hd.trans (mul_le_mul_of_nonneg_left ?_ (length_pos h).le)
  linarith [clock_error h (le_of_lt ht)]

private theorem branch_discard (h : r.Rows n T e) {t : ℕ} (ht : t < T - 1) :
    ‖r.branch t * r.history t - r.history t‖ ≤
      (T : ℝ) * (7 * (T : ℝ) * ((T : ℝ) + 1) * e + 2 * e) := by
  cases htest : r.test t with
  | none =>
    have he := h.nonneg
    simp only [branch, htest, one_mul, sub_self, norm_zero]
    positivity
  | some i =>
    have hreg := counter_error h i (le_of_lt ht)
    have hcomm := h.counter_comm_zero i i t ht
    simp only [branch, htest]
    by_cases hz : r.value i t = 0
    · rw [ite_eq_left hz, projection_discard]
      have hztest := Cycle.zero_test (increment_pos h).le (h.slack_pos i t)
        (contraction_complement (h.zero_project i t)) (history_contract h t)
        (h.positive_test i t ht) (by rw [commutator_complement])
      have hgap := apply_gap h (norm_nonneg _) le_rfl hztest
      refine hgap.trans (mul_le_mul_of_nonneg_left ?_ (length_pos h).le)
      simp only [hz, zero_smul, sub_zero] at hreg
      linarith
    · rw [ite_eq_right hz, complement_discard]
      have hgap := (h.gap i t ht htest).resolve_left hz
      have hp := Cycle.positive_test ((increment_pos h).le.trans hgap)
        (contraction_projection (h.zero_project i t)) (history_contract h t)
        (h.zero_test i t ht) hcomm
      have hb := apply_gap h (norm_nonneg _) hgap hp
      exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) (length_pos h).le)

/-- On one level, following the tested branch at each tick discards at most
`33 T^4 e` in Frobenius norm. The bound includes the clock reset and rollover
flag, the selected state's initialization and transition, and both outcomes
of a counter test. The register estimates precede the discarded-mass estimate. -/
theorem history_quartic (h : r.Rows n T e) {t : ℕ} (ht : t ≤ T - 1) :
    ‖r.history t - r.startFlag‖ ≤ 33 * (T : ℝ) ^ 4 * e := by
  have he := h.nonneg
  have h₁ : (1 : ℝ) ≤ T := length_ge_one h
  have h₂ : (T : ℝ) ≤ (T : ℝ) ^ 2 := by
    simpa only [pow_one] using (pow_le_pow_right₀ h₁ (show 1 ≤ 2 by omega))
  have h₃ : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 3 := pow_le_pow_right₀ h₁ (by omega)
  have hstep : ∀ j < T - 1, ‖r.history (j + 1) - r.history j‖ ≤ 33 * (T : ℝ) ^ 3 * e := by
    intro j hj
    have hb := branch_discard h hj
    have hc := clock_discard h hj
    have hs : ‖r.state j * r.history j - r.history j‖ ≤ e := by
      rw [projection_discard]
      exact state_error h (le_of_lt hj)
    rw [history, transition]
    apply (discard_three (contraction_complement (h.flag_project j))
      (contraction_projection (h.state_project j))).trans
    calc
      _ ≤ 2 * ((T : ℝ) * (7 * (T : ℝ) * ((T : ℝ) + 1) * e + 2 * e)) + e := by
        linarith only [hb, hc, hs]
      _ = (14 * (T : ℝ) ^ 3 + 14 * (T : ℝ) ^ 2 + 4 * (T : ℝ) + 1) * e := by ring
      _ ≤ 33 * (T : ℝ) ^ 3 * e := mul_le_mul_of_nonneg_right (by linarith) he
  have htT : (t : ℝ) ≤ T := by exact_mod_cast (show t ≤ T by omega)
  calc
    ‖r.history t - r.startFlag‖ ≤ (t : ℝ) * (33 * (T : ℝ) ^ 3 * e) := history_error r.history hstep t ht
    _ ≤ (T : ℝ) * (33 * (T : ℝ) ^ 3 * e) := mul_le_mul_of_nonneg_right htT (by positivity)
    _ = _ := by ring

/-- Transfer a localized output or test residual to the initial clock flag. -/
theorem residual_on_start (h : r.Rows n T e) {t : ℕ} (ht : t < T - 1) {F : Mat N}
    {u M : ℝ} (hF : opNorm F ≤ M) (hrow : ‖F * r.transition t‖ ≤ u) :
    ‖F * r.startFlag‖ ≤ u + M * (33 * (T : ℝ) ^ 4 * e) := by
  have hd : ‖r.transition t * r.history t - r.startFlag‖ ≤ 33 * (T : ℝ) ^ 4 * e := by
    rw [← history.eq_2 r t]
    exact history_quartic h (by omega)
  exact replace_history (history_contract h t) hrow hF hd ((opNorm_nonneg F).trans hF)

end Trace
end Networks.MatrixMachine.History

#print axioms Networks.MatrixMachine.History.Trace.history_quartic
#print axioms Networks.MatrixMachine.History.Trace.residual_on_start
