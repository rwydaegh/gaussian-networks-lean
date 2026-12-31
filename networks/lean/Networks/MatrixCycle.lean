import Networks.MatrixProgram
import Networks.MatrixMachineHistory

/-! Read back all the signed polynomial rows printed by a counter program on a
single level. The local hypotheses are the translated clock, state, counter,
letter and register equations, with one common absolute Frobenius error. -/

noncomputable section
namespace Networks.MatrixProgram

open Networks.MatrixClock Networks.MatrixPrintWords Networks.MatrixSweep
open Networks.MatrixMachine.History
open scoped Matrix Matrix.Norms.Frobenius
variable {N T n : ℕ} {ι κ : Type*} {e : ℝ}

theorem script_length (terms : List (Bool × List ι)) :
    (terms.flatMap termScript).length = terms.length + letters terms := by
  induction terms with
  | nil => simp [letters]
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [letters, termScript, List.length_append, List.length_map, List.length_cons,
      List.length_nil, List.map_cons, List.sum_cons]
    omega

theorem Emits.size {op : ℕ → Op ι} {t : ℕ} {terms : List (Bool × List ι)}
    (h : Emits op t terms) : terms.length + letters terms ≤ t := by
  obtain ⟨before, hb⟩ := h.2
  have hl : (tape op t).length ≤ t+1 := by
    unfold tape
    exact (List.length_filter_le _ _).trans (by simp)
  rw [hb, List.length_append, List.length_cons, script_length] at hl
  omega

/-- After the reset at time zero, the translated registers at tick t have
shift index t+1. The last clock position is reserved for that reset. -/
structure Level (N n T : ℕ) (ι κ : Type*) (e : ℝ) where
  trace : Trace N κ
  rows : trace.Rows n T e
  op : ℕ → Op ι
  X : ι → Mat N
  U : Mat N
  Z : Mat N
  Y : Mat N
  unitary : Uᵀ * U = 1
  contract : Contraction U
  counter : Contraction trace.startClock
  clock0 : trace.clock 0 = Uᵀ * trace.startClock * U
  letter : ∀ i, Contraction (X i)
  comm : ∀ i, ‖X i * U - U * X i‖ ≤ e
  zc : Contraction Z
  yc : Contraction Y
  resetZ : ‖(shift U Z 1 - 1) * trace.startFlag‖ ≤ e
  resetY : ‖shift U Y 1 * trace.startFlag‖ ≤ e
  writeZ : ∀ t < T - 1, ‖(shift U Z (t+2) - (op t).restart • (1 : Mat N) -
    shift U ((op t).factor X) (t+1) * shift U Z (t+1)) * trace.transition t‖ ≤ e
  writeY : ∀ t < T - 1, ‖(shift U Y (t+2) - (op t).keep • shift U Y (t+1) -
    (op t).addend T • shift U Z (t+1)) * trace.transition t‖ ≤ e
  test : ∀ t < T - 1, op t = .clear → ‖shift U Y (t+1) * trace.transition t‖ ≤ e

namespace Level
variable (s : Level N n T ι κ e)

def run : MatrixOutput.Run N T e (33*(T : ℝ)^4*e) where
  U := s.U
  K := s.trace.startClock
  H := s.trace.startFlag
  X t := (s.op t).factor s.X
  S := s.trace.transition
  ξ := s.trace.history
  Z t := shift s.U s.Z (t+1)
  Y t := shift s.U s.Y (t+1)
  z t := (ideal T s.X s.op t).1
  y t := (ideal T s.X s.op t).2
  b t := (s.op t).restart
  c t := (s.op t).keep
  r t := (s.op t).addend T
  length_pos := by
    have h : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) s.rows.length
    exact_mod_cast h
  defect_nonneg := s.rows.nonneg
  discard_nonneg := by have := s.rows.nonneg; positivity
  unitary := s.unitary
  contract := s.contract
  counter := s.counter
  marker := contraction_projection s.rows.start_project
  clock := by rw [← s.clock0]; exact s.rows.start_clock_update
  letter t _ := (s.op t).contraction _ s.letter
  comm t _ := (s.op t).comm s.rows.nonneg s.comm
  cb t _ := (s.op t).restart_le
  cc t _ := (s.op t).keep_le
  cr t _ := (s.op t).addend_le T
  zc t _ := shift_contract s.contract s.zc _
  yc t _ := shift_contract s.contract s.yc _
  history t _ := Trace.history_contract s.rows t
  discard t ht := Trace.history_quartic s.rows (t := t+1) ht
  resetZ := by rw [ideal_zero]; exact s.resetZ
  resetY := by simp only [ideal_zero, sub_zero]; exact s.resetY
  word t _ := by rw [ideal_succ]; rfl
  accum t _ := by rw [ideal_succ]; rfl
  writeZ := s.writeZ
  writeY := s.writeY

/-- The uniform row estimate needs no prior bound on the register error,
the discarded history, the number of row terms, or the number of letters. -/
theorem row_error {t : ℕ} (ht : t < T - 1) {terms : List (Bool × List ι)}
    (hemits : Emits s.op t terms) :
    ‖eval s.X terms‖ ≤ 818 * (T : ℝ)^7 * e := by
  have hsize := hemits.size
  obtain ⟨hop, hcomm⟩ := bounds_of_orthogonal (terms := terms) (T := T)
    s.letter s.unitary s.comm s.rows.nonneg (by omega) (by omega)
  have he := s.run.whole_error ht (s.test t ht hemits.1) (eval s.X terms)
    (hemits.correct s.run.length_pos s.X) hop hcomm (C := 33) le_rfl
  norm_num only [show (26 + 24*33 : ℝ) = 818 by norm_num] at he
  exact he

theorem row_error_dyadic {t : ℕ} (ht : t < T - 1) {terms : List (Bool × List ι)}
    (hemits : Emits s.op t terms) {L A δ : ℝ} (hT : (T : ℝ) = L * 2^n)
    (he : e ≤ A * 2^n * δ) :
    ‖eval s.X terms‖ ≤ (818 * L^7 * A) * 256^n * δ := by
  refine (s.row_error ht hemits).trans
    ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 818 * (T : ℝ)^7)).trans ?_)
  rw [hT, mul_pow, ← pow_mul, Nat.mul_comm n 7, pow_mul,
      show (256 : ℝ) = 2^7 * 2 by norm_num, mul_pow (2^7 : ℝ)]
  exact le_of_eq (by ring)

end Level
end Networks.MatrixProgram
#print axioms Networks.MatrixProgram.Level.row_error_dyadic
