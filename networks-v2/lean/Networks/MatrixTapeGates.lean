import Networks.MatrixTapeTrace

/-! Read clock and branch indicators in a single slot. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Networks.MatrixClock Networks.MatrixMachine.History
open scoped Matrix Fin.NatCast Classical

variable {d n T : ℕ} {Q ι κ : Type} {p : Control Q ι κ}
variable {w : Path p n T}

@[simp] theorem store_const_one (d T : ℕ) : store d T (fun _ => 1) = 1 := map_one _

@[simp] theorem store_const_zero (d T : ℕ) : store d T (fun _ => 0) = 0 := map_zero _

theorem store_zero_of {A : Fin T → Mat d} (h : ∀ s, A s = 0) : store d T A = 0 := by
  rw [funext h, store_const_zero]

theorem store_const_smul (d T : ℕ) (a : ℝ) :
    store d T (fun _ => a • 1) = a • 1 := by
  change store d T (a • (1 : Fin T → Mat d)) = a • 1
  rw [store_smul, map_one]

theorem store_comp {A : Fin T → Mat d} :
    1 - store d T A = store d T (fun s => 1 - A s) := by
  change 1 - store d T A = store d T (1 - A)
  rw [map_sub, map_one]

theorem store_sub {A B : Fin T → Mat d} :
    store d T A - store d T B = store d T (fun s => A s - B s) := (map_sub _ A B).symm

theorem store_add {A B : Fin T → Mat d} :
    store d T A + store d T B = store d T (fun s => A s + B s) := (map_add _ A B).symm

theorem store_mul {A B : Fin T → Mat d} :
    store d T A * store d T B = store d T (fun s => A s * B s) := (map_mul _ A B).symm

theorem store_scale {A : Fin T → Mat d} (a : ℝ) :
    a • store d T A = store d T (fun s => a • A s) := (store_smul a A).symm

theorem store_comm_mark (a : Fin T → ℝ) (g : Fin T → Prop) :
    store d T (fun s => a s • 1) * store d T (fun s => mark d (g s)) =
      store d T (fun s => mark d (g s)) * store d T (fun s => a s • 1) := by
  rw [store_mul, store_mul]
  congr 1
  funext s
  by_cases h : g s <;> simp [mark, h]

theorem slot_next_val [NeZero T] (s : Fin T) : (s + 1).val = (s.val + 1) % T := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

theorem slot_next_val_active [NeZero T] (s : Fin T) (h : s.val < T - 1) :
    (s + 1).val = s.val + 1 := by
  rw [slot_next_val, Nat.mod_eq_of_lt (by omega)]

theorem slot_next_val_reset [NeZero T] (s : Fin T) (h : s.val = T - 1) :
    (s + 1).val = 0 := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne T)
  rw [slot_next_val, show s.val + 1 = T by omega, Nat.mod_self]

/-- The gate fires exactly on nonfinal slots in the selected state. If
there is a test, only the matching branch fires. -/
def Selected (w : Path p n T) (s : Fin T) (q : Q) (b : Bool) : Prop :=
  s.val < T - 1 ∧ w.state s.val = q ∧ (p.test q = none ∨ b = w.bit s.val)

private def guardBlocks (d : ℕ) (w : Path p n T) (q : Q) (b : Bool) : Fin T → Mat d :=
  match p.test q with
  | none => fun _ => 1
  | some i => if b then zeroBlocks d w i else fun s => 1 - zeroBlocks d w i s

private theorem guard_stored [NeZero T] (w : Path p n T) (X : ι → Mat d) (q : Q) (b : Bool) :
    (localOfPath w X).guard p q b = store d T (guardBlocks d w q b) := by
  cases hq : p.test q <;> cases b <;>
    simp [Local.guard, guardBlocks, hq, localOfPath, store_comp]

set_option maxHeartbeats 600000 in
theorem gate_stored [NeZero T] (w : Path p n T) (X : ι → Mat d) (q : Q) (b : Bool) :
    (localOfPath w X).gate p q b = store d T (fun s => mark d (Selected w s q b)) := by
  rw [Local.gate, guard_stored]
  change (1 - store d T (flagBlocks d T)) * store d T (stateBlocks d w q) *
    store d T (guardBlocks d w q b) = _
  rw [store_comp, store_mul, store_mul]
  congr 1
  funext s
  by_cases hs : s.val < T - 1
  · have hs' : s.val ≠ T - 1 := by omega
    by_cases hq : w.state s.val = q
    · cases htest : p.test q with
      | none => simp [flagBlocks, stateBlocks, guardBlocks, htest, mark, Selected, hs, hs', hq]
      | some i =>
        have hbit := w.correct s.val hs i (hq.symm ▸ htest)
        cases hb : w.bit s.val <;> cases b <;>
          simp_all [flagBlocks, stateBlocks, guardBlocks, zeroBlocks, mark, Selected]
    · simp [flagBlocks, stateBlocks, mark, Selected, hs, hs', hq]
  · have hs' : s.val = T - 1 := by have := s.isLt; omega
    simp [flagBlocks, mark, Selected, hs']

theorem selected_value {α : Type*} {s : Fin T} {q : Q} {b : Bool}
    (hs : Selected w s q b) (f : Bool → α) (h : p.test q = none → f true = f false) :
    f b = f (w.bit s.val) := by
  rcases hs.2.2 with ht | hb
  · have hf := h ht
    cases b <;> cases w.bit s.val <;> simp [hf]
  · rw [hb]

theorem selected_next [NeZero T] (hw : Admissible w) {s : Fin T} {q : Q} {b : Bool}
    (hs : Selected w s q b) : w.state (s + 1).val = p.next q b := by
  rw [slot_next_val_active s hs.1, w.step _ hs.1, hs.2.1]
  exact (selected_value hs (p.next q) (fun ht => (hw.untested q ht).1)).symm

theorem selected_update [NeZero T] (hw : Admissible w) {s : Fin T} {q : Q} {b : Bool}
    (hs : Selected w s q b) (i : κ) :
    w.value i (s + 1).val = p.slope q b i * w.value i s.val + p.offset q b i := by
  rw [slot_next_val_active s hs.1, w.update i _ hs.1, hs.2.1]
  rw [selected_value hs (p.slope q) (fun ht => (hw.untested q ht).2.2.1),
    selected_value hs (p.offset q) (fun ht => (hw.untested q ht).2.2.2)]

theorem selected_output (hw : Admissible w) {s : Fin T} {q : Q} {b : Bool}
    (hs : Selected w s q b) : p.output q b = w.script s.val := by
  rw [Path.script, hs.2.1]
  exact selected_value hs (p.output q) (fun ht => (hw.untested q ht).2.1)

end Networks.MatrixProgram.Tape
