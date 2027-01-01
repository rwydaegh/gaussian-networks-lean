import Networks.MatrixTapeGates

/-! Check each stationary controller equation on the exact cyclic tape. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Networks.MatrixClock Networks.MatrixMachine.History
open scoped Matrix Matrix.Norms.Frobenius Fin.NatCast Classical

variable {d n T : ℕ} [NeZero T] {Q ι κ : Type} {p : Control Q ι κ}
variable {w : Path p n T} {X : ι → Mat d}

private theorem period_pos : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)

private theorem period_increment : (T : ℝ) * increment T = 1 := mul_inv_cancel₀ period_pos.ne'

private theorem active_residual {q : Q} {b : Bool} {A : Fin T → Mat d}
    (h : ∀ s, Selected w s q b → A s = 0) :
    store d T A * (localOfPath w X).gate p q b = 0 := by
  rw [gate_stored, store_mul]
  apply store_zero_of
  intro s
  by_cases hs : Selected w s q b <;> simp [mark, hs, h]

omit [NeZero T] in
private theorem reset_residual {A : Fin T → Mat d} (h : ∀ s : Fin T, s.val = T - 1 → A s = 0) :
    store d T A * store d T (flagBlocks d T) = 0 := by
  rw [store_mul]
  apply store_zero_of
  intro s
  by_cases hs : s.val = T - 1 <;> simp [flagBlocks, mark, hs, h]

private theorem clock_initial_slot {s : Fin T} (hs : s.val = T - 1) :
    clockBlocks d T s - (1 - increment T) • (1 : Mat d) = 0 := by
  rw [clockBlocks, hs, ← sub_smul]
  have hp := Nat.pos_of_ne_zero (NeZero.ne T)
  have he : (((T - 1 : ℕ) : ℝ) * increment T - (1 - increment T)) = 0 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, period_increment]
    ring
  rw [he, zero_smul]

private theorem clock_step_slot (s : Fin T) :
    clockBlocks d T (s + 1) - clockBlocks d T s - increment T • (1 : Mat d) + flagBlocks d T s = 0 := by
  by_cases hs : s.val = T - 1
  · have hh := clock_initial_slot (d := d) hs
    simp only [clockBlocks, slot_next_val_reset s hs, Nat.cast_zero, zero_mul, zero_smul,
      flagBlocks, mark, hs, ite_true]
    rw [clockBlocks, sub_eq_zero, hs] at hh
    rw [hh]
    module
  · have ha : s.val < T - 1 := by have := s.isLt; omega
    simp only [clockBlocks, slot_next_val_active s ha, Nat.cast_succ, flagBlocks, mark, hs,
      ite_false, add_zero, ← sub_smul]
    rw [show (((s.val : ℝ) + 1) * increment T - (s.val : ℝ) * increment T - increment T) = 0 by ring,
      zero_smul]

private theorem factor_stored (o : Op ι) :
    o.factor (localOfPath w X).X = store d T (fun _ => o.factor X) := by
  cases o <;> simp [Op.factor, localOfPath, lift] <;> rfl

private theorem local_clock_flag  :
    let m := localOfPath w X
    (m.K - (1 - increment T) • (1 : Mat (d*T))) * m.H = 0 := by
  dsimp only
  simp only [localOfPath, ← store_const_smul d T (1 - increment T), store_sub]
  apply reset_residual
  exact fun _ => clock_initial_slot

private theorem local_clock_update  :
    let m := localOfPath w X
    m.advance m.K - m.K - increment T • (1 : Mat (d*T)) + m.H = 0 := by
  dsimp only
  simp only [localOfPath, Local.advance, clockShift_advance, ← store_const_smul d T (increment T),
    store_sub, store_add]
  exact store_zero_of clock_step_slot

private theorem local_initial_state  :
    let m := localOfPath w X
    (1 - m.advance (m.P p.init)) * m.H = 0 := by
  dsimp only
  simp only [localOfPath, Local.advance, clockShift_advance, store_comp]
  apply reset_residual
  intro s hs
  simp [stateBlocks, slot_next_val_reset s hs, w.init, mark]

private theorem local_next_state (hw : Admissible w) (q : Q) (b : Bool) :
    let m := localOfPath w X
    (1 - m.advance (m.P (p.next q b))) * m.gate p q b = 0 := by
  dsimp only
  simp only [localOfPath, Local.advance, clockShift_advance, store_comp]
  apply active_residual
  intro s hs
  simp [stateBlocks, selected_next hw hs, mark]

private theorem local_counter_initial (i : κ) :
    let m := localOfPath w X
    (m.advance (m.C i) - p.initial i • (1 : Mat (d*T))) * m.H = 0 := by
  dsimp only
  simp only [localOfPath, Local.advance, clockShift_advance, ← store_const_smul d T (p.initial i), store_sub]
  apply reset_residual
  intro s hs
  simp [counterBlocks, slot_next_val_reset s hs, w.initial]

private theorem local_counter_update (hw : Admissible w) (i : κ) (q : Q) (b : Bool) :
    let m := localOfPath w X
    (m.advance (m.C i) - p.slope q b i • m.C i - p.offset q b i • (1 : Mat (d*T))) * m.gate p q b = 0 := by
  dsimp only
  simp only [localOfPath, Local.advance, clockShift_advance, store_scale,
    ← store_const_smul d T (p.offset q b i), store_sub]
  apply active_residual
  intro s hs
  simp only [counterBlocks, selected_update hw hs i, add_smul, mul_smul]
  abel

private theorem local_zero_test (i : κ) :
    let m := localOfPath w X
    m.C i * m.F i = 0 := by
  dsimp only
  simp only [localOfPath, store_mul]
  apply store_zero_of
  intro s
  by_cases hz : w.value i s.val = 0 <;> simp [counterBlocks, zeroBlocks, mark, hz]

private theorem local_positive_test (hw : Admissible w) (i : κ) :
    let m := localOfPath w X
    (m.C i - increment T • (1 : Mat (d*T)) - m.B i) * (1 - m.F i) = 0 := by
  dsimp only
  simp only [localOfPath, ← store_const_smul d T (increment T), store_comp, store_sub, store_mul]
  apply store_zero_of
  intro s
  by_cases hz : w.value i s.val = 0
  · simp [zeroBlocks, mark, hz]
  · have hp := (hw.gap i s.val s.isLt).resolve_left hz
    simp [zeroBlocks, slackBlocks, counterBlocks, mark, hz, max_eq_right (sub_nonneg.mpr hp), ← sub_smul]

private theorem local_resetZ  :
    let m := localOfPath w X
    (m.advance m.Z - 1) * m.H = 0 := by
  dsimp only
  rw [show (localOfPath w X).advance (localOfPath w X).Z =
    store d T (fun s => wordBlocks w X (s + 1)) from clockShift_advance _]
  rw [← store_const_one d T, store_sub]
  apply reset_residual
  intro s hs
  simp [wordBlocks, slot_next_val_reset s hs]

private theorem local_resetY  :
    let m := localOfPath w X
    m.advance m.Y * m.H = 0 := by
  dsimp only
  rw [show (localOfPath w X).advance (localOfPath w X).Y =
    store d T (fun s => sumBlocks w X (s + 1)) from clockShift_advance _]
  apply reset_residual
  intro s hs
  simp [sumBlocks, slot_next_val_reset s hs]

private theorem local_writeZ (hw : Admissible w) (q : Q) (b : Bool) :
    let m := localOfPath w X
    (m.advance m.Z - (p.output q b).restart • (1 : Mat (d*T)) - (p.output q b).factor m.X * m.Z) * m.gate p q b = 0 := by
  dsimp only
  rw [show (localOfPath w X).advance (localOfPath w X).Z =
    store d T (fun s => wordBlocks w X (s + 1)) from clockShift_advance _, factor_stored,
    ← store_const_smul d T (p.output q b).restart]
  change (store d T _ - store d T _ - store d T _ * store d T _) * (localOfPath w X).gate p q b = 0
  rw [store_mul, store_sub, store_sub]
  apply active_residual
  intro s hs
  rw [selected_output hw hs]
  simp only [wordBlocks, slot_next_val_active s hs.1, ideal_succ, update]
  abel

private theorem local_writeY (hw : Admissible w) (q : Q) (b : Bool) :
    let m := localOfPath w X
    (m.advance m.Y - (p.output q b).keep • m.Y - (p.output q b).addend T • m.Z) * m.gate p q b = 0 := by
  dsimp only
  simp only [localOfPath, Local.advance, clockShift_advance, store_scale, store_sub]
  apply active_residual
  intro s hs
  rw [selected_output hw hs]
  simp only [sumBlocks, wordBlocks, slot_next_val_active s hs.1, ideal_succ, update]
  abel

private theorem local_test (hw : Admissible w) (hsolve : Solves w X) (q : Q) (b : Bool) (hb : p.output q b = .clear) :
    let m := localOfPath w X
    m.Y * m.gate p q b = 0 := by
  dsimp only
  apply active_residual
  intro s hs
  exact hsolve _ hs.1 ((selected_output hw hs).symm.trans hb)

set_option maxHeartbeats 2000000 in
/-- The stationary clock, program, and output equations hold with zero
residual on the cyclic realization. -/
theorem output_rows (hw : Admissible w) (hX : ∀ i, Contraction (X i)) (hsolve : Solves w X) :
    (localOfPath w X).OutputRows p T 0 where
  nonneg := le_rfl
  unitary := (valid w X hX).unitary
  contract := (valid w X hX).contract
  counter := (valid w X hX).counter
  flag_project := (valid w X hX).flag_project
  state_project := (valid w X hX).state_project
  zero_project := (valid w X hX).zero_project
  slack_pos := (valid w X hX).slack_pos
  letter := (valid w X hX).letter
  zc := (valid w X hX).zc
  yc := (valid w X hX).yc
  clock_flag := norm_le_zero_iff.mpr (local_clock_flag (w := w) (X := X))
  clock_update := norm_le_zero_iff.mpr (local_clock_update (w := w) (X := X))
  initial_state := norm_le_zero_iff.mpr (local_initial_state (w := w) (X := X))
  next_state q b := norm_le_zero_iff.mpr (local_next_state (w := w) (X := X) hw q b)
  counter_initial i := norm_le_zero_iff.mpr (local_counter_initial (w := w) (X := X) i)
  counter_update i q b := norm_le_zero_iff.mpr (local_counter_update (w := w) (X := X) hw i q b)
  zero_test i := norm_le_zero_iff.mpr (local_zero_test (w := w) (X := X) i)
  positive_test i := norm_le_zero_iff.mpr (local_positive_test (w := w) (X := X) hw i)
  counter_comm_flag i := norm_le_zero_iff.mpr <| sub_eq_zero.mpr (store_comm_mark (fun s => w.value i s.val) _)
  counter_comm_state i q := norm_le_zero_iff.mpr <| sub_eq_zero.mpr (store_comm_mark (fun s => w.value i s.val) _)
  counter_comm_zero i j := norm_le_zero_iff.mpr <| sub_eq_zero.mpr (store_comm_mark (fun s => w.value i s.val) _)
  clock_comm_flag := norm_le_zero_iff.mpr <| sub_eq_zero.mpr (store_comm_mark (fun s => s.val * increment T) _)
  clock_comm_state q := norm_le_zero_iff.mpr <| sub_eq_zero.mpr (store_comm_mark (fun s => s.val * increment T) _)
  clock_comm_zero j := norm_le_zero_iff.mpr <| sub_eq_zero.mpr (store_comm_mark (fun s => s.val * increment T) _)
  comm i := norm_le_zero_iff.mpr <| sub_eq_zero.mpr (lift_commutes (X i))
  resetZ := norm_le_zero_iff.mpr (local_resetZ (w := w) (X := X))
  resetY := norm_le_zero_iff.mpr (local_resetY (w := w) (X := X))
  writeZ q b := norm_le_zero_iff.mpr (local_writeZ (w := w) (X := X) hw q b)
  writeY q b := norm_le_zero_iff.mpr (local_writeY (w := w) (X := X) hw q b)
  test q b hb := norm_le_zero_iff.mpr (local_test (w := w) (X := X) hw hsolve q b hb)

end Networks.MatrixProgram.Tape
