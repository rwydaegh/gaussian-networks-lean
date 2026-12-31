import Networks.MatrixController
import Networks.MatrixTranslate

/-! Derive the equations along a selected trace by translating the stationary
rows of one finite controller. -/

noncomputable section

namespace Networks.MatrixProgram.Local

open Networks.MatrixClock Networks.MatrixSweep Networks.MatrixMachine.History
open scoped Matrix Matrix.Norms.Frobenius

variable {N n T : ℕ} {Q ι κ : Type*} {e : ℝ}
variable {m : Local N Q ι κ} {p : Control Q ι κ}

private theorem guard_shift (h : m.Rows p T e) (w : Path p n T) {t : ℕ} (ht : t < T - 1) :
    shift m.U (m.guard p (w.state t) (w.bit t)) (t + 1) = (m.trace p w).branch t := by
  cases htest : p.test (w.state t) with
  | none => simp [guard, Trace.branch, trace, htest, shift_one h.unitary]
  | some i =>
    have hb := w.correct t ht i htest
    by_cases hz : w.value i t = 0
    · have hbit := hb.mpr hz
      simp [guard, Trace.branch, trace, htest, hz, hbit]
    · have hbit : w.bit t = false := Bool.eq_false_iff.mpr (fun hh => hz (hb.mp hh))
      simp [guard, Trace.branch, trace, htest, hz, hbit, shift_sub h.unitary, shift_one h.unitary]

/-- The selected stationary gate translates to the history factor for this tick. -/
theorem gate_shift (h : m.Rows p T e) (w : Path p n T) {t : ℕ} (ht : t < T - 1) :
    shift m.U (m.gate p (w.state t) (w.bit t)) (t + 1) = (m.trace p w).transition t := by
  simp only [gate, shift_mul h.unitary, shift_sub h.unitary, shift_one h.unitary,
    guard_shift h w ht, Trace.transition, trace]

private theorem shift_advance (h : m.Rows p T e) (X : Mat N) (t : ℕ) :
    shift m.U (m.advance X) t = shift m.U X (t + 1) := shift_next h.unitary X t

set_option maxHeartbeats 1600000 in
/-- Each row used to estimate the retained history follows from the stationary
matrix equations and the intended scalar execution. -/
theorem trace_rows (h : m.Rows p T e) (w : Path p n T) : (m.trace p w).Rows n T e where
  length := w.length
  nonneg := h.nonneg
  start_project := h.flag_project
  flag_project t := shift_projection h.unitary h.flag_project (t + 1)
  state_project t := shift_projection h.unitary (h.state_project (w.state t)) (t + 1)
  zero_project i t := shift_projection h.unitary (h.zero_project i) (t + 1)
  slack_pos i t := shift_psd h.unitary (h.slack_pos i) (t + 1)
  start_clock_flag := h.clock_flag
  start_clock_update := h.clock_update
  clock_flag t _ := by
    simpa only [trace, shift_mul h.unitary, shift_sub h.unitary, shift_smul h.unitary,
      shift_one h.unitary] using shift_residual h.unitary (t + 1) h.clock_flag
  clock_update t _ := translated_clock h.contract h.unitary h.clock_update (t + 1)
  initial_state := by
    change ‖(1 - m.advance (m.P (w.state 0))) * m.H‖ ≤ e
    rw [w.init]
    exact h.initial_state
  next_state t ht := by
    have hs := shift_residual h.unitary (t + 1) (h.next_state (w.state t) (w.bit t))
    simpa only [shift_mul h.unitary, shift_sub h.unitary, shift_one h.unitary, shift_advance h,
      gate_shift h w ht, trace, w.step t ht] using hs
  counter_initial i := by
    change ‖(m.advance (m.C i) - w.value i 0 • (1 : Mat N)) * m.H‖ ≤ e
    rw [w.initial]
    exact h.counter_initial i
  counter_update i t ht := by
    have hs := shift_residual h.unitary (t + 1) (h.counter_update i (w.state t) (w.bit t))
    simpa only [shift_mul h.unitary, shift_sub h.unitary, shift_smul h.unitary,
      shift_one h.unitary, shift_advance h, gate_shift h w ht, trace] using hs
  value_update := w.update
  slope_bound := w.bound
  zero_test i t _ := by
    simpa only [trace, shift_mul h.unitary] using shift_residual h.unitary (t + 1) (h.zero_test i)
  positive_test i t _ := by
    simpa only [trace, shift_mul h.unitary, shift_sub h.unitary, shift_smul h.unitary,
      shift_one h.unitary] using shift_residual h.unitary (t + 1) (h.positive_test i)
  gap := w.gap
  counter_comm_flag i t _ := by
    simpa only [trace, shift_sub h.unitary, shift_mul h.unitary] using
      shift_residual h.unitary (t + 1) (h.counter_comm_flag i)
  counter_comm_state i t _ := by
    simpa only [trace, shift_sub h.unitary, shift_mul h.unitary] using
      shift_residual h.unitary (t + 1) (h.counter_comm_state i (w.state t))
  counter_comm_zero i j t _ := by
    simpa only [trace, shift_sub h.unitary, shift_mul h.unitary] using
      shift_residual h.unitary (t + 1) (h.counter_comm_zero i j)
  clock_comm_flag t _ := by
    simpa only [trace, shift_sub h.unitary, shift_mul h.unitary] using
      shift_residual h.unitary (t + 1) h.clock_comm_flag
  clock_comm_state t _ := by
    simpa only [trace, shift_sub h.unitary, shift_mul h.unitary] using
      shift_residual h.unitary (t + 1) (h.clock_comm_state (w.state t))
  clock_comm_zero j t _ := by
    simpa only [trace, shift_sub h.unitary, shift_mul h.unitary] using
      shift_residual h.unitary (t + 1) (h.clock_comm_zero j)

end Networks.MatrixProgram.Local

#print axioms Networks.MatrixProgram.Local.gate_shift
#print axioms Networks.MatrixProgram.Local.trace_rows
