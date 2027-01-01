import Networks.SeedGatePrinterAddress
import Networks.MatrixGateRows
import Networks.LoopPrinterCursor

/-! A fixed counter program prints all four branch tests of every tableau gate.
The tag is copied before dispatch so that the loop restores all its counters. -/

namespace Networks.SeedGatePrinter

open MatrixCompile MatrixCompile.Command SeedTableau
open SeedTableauArith (gateTag gateLeft gateRight)
open MatrixProgram (Op)
open MatrixPrinted (Symbol)
open Turing

noncomputable section

variable {κ : Type} {K n : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def branch (d k : ℕ) (R : Register n ↪ κ) : Command κ (Symbol d k) :=
  .seq (copy (R (.field .tag)) (R .selector) (R .scratch))
    (GateRow.program d k (fun r => R (.field (operand r))) (R .loop) (R .scratch) (R .selector))

theorem exec_branch [DecidableEq κ] (d k : ℕ) (tm : MultiTapeTM K Bool S)
    (R : Register n ↪ κ) (v : Values κ) (m T B : ℕ) (i : Fin (wireCount K S m T))
    (hf : ∀ f, v (R (.field f)) = (addresses tm f).eval (input m T i.val))
    (hl : v (R .loop) = 0) (hs : v (R .scratch) = 0) (hz : v (R .selector) = 0) :
    ∃ xs, Exec (branch d k R) v xs v ∧
      xs.filter Op.active = rowCodes (GateRow.rows (circuit tm m T) B d k i) ∧
      xs.length ≤ 2 + 100000 * (m + T + wireCount K S m T + B + 1) := by
  let tag := gateTag tm m T i.val
  have ht : v (R (.field .tag)) = tag := (hf .tag).trans (addresses_tag tm m T i.val)
  obtain ⟨hvalid, hinput⟩ := tag_valid tm m T i.val
  let u := setReg v (R .selector) tag
  have hc : Exec (copy (ι := Symbol d k) (R (.field .tag)) (R .selector) (R .scratch)) v
      (List.replicate (5 * tag + 2) .idle) u := by
    simpa only [u, ht, hz, Nat.zero_add] using
      exec_copy (ι := Symbol d k) (src := R (.field .tag)) (dst := R .selector)
        (by simp [R.injective.eq_iff]) (by simp [R.injective.eq_iff])
        (by simp [R.injective.eq_iff]) v hs
  have haddr (r : GateRow.Operand) : u (R (.field (operand r))) =
      GateRow.address tag m i.val (gateLeft tm m T i.val) (gateRight tm m T i.val) r :=
    (setReg_other _ (by simp [R.injective.eq_iff]) _).trans
      ((hf _).trans (addresses_exact tm m T i.val r))
  obtain ⟨xs, he, hfilt, hlen⟩ := GateRow.exec_program (circuit tm m T) B d k i
    hvalid hinput (SeedTableauArith.gate_eq_decode tm m T i.val)
    (fun r => R (.field (operand r))) (loop := R .loop) (scratch := R .scratch)
    (selector := R .selector) (by simp [R.injective.eq_iff])
    (by simp [R.injective.eq_iff]) (by simp [R.injective.eq_iff]) (by simp [R.injective.eq_iff])
    (by simp [R.injective.eq_iff]) (by simp [R.injective.eq_iff]) u haddr
    (by simp [u, R.injective.eq_iff, hl]) (by simp [u, R.injective.eq_iff, hs])
    (setReg_self _ _ _)
  have hrestore : setReg u (R .selector) 0 = v := by
    funext j
    by_cases hj : j = R .selector <;> simp [u, hj, hz]
  rw [hrestore] at he
  refine ⟨_, hc.seq he, ?_, ?_⟩
  · simp [hfilt, Op.active]
  · simp only [List.length_append, List.length_replicate]
    change tag < 6 at hvalid
    change xs.length ≤ 2006 * (m + wireCount K S m T + B + 2) at hlen
    omega

def budget (tm : MultiTapeTM K Bool S) : ℕ → ℕ :=
  LoopPrinter.totalCost (LoopPrinter.bindTime (addresses tm))

theorem budget_polynomial (tm : MultiTapeTM K Bool S) :
    ∃ C q : ℕ, ∀ M, budget tm M ≤ C * (M + 1)^q :=
  LoopPrinter.totalCost_polynomial (LoopPrinter.bindTime_polynomial (addresses tm))

def body (d k : ℕ) (tm : MultiTapeTM K Bool S) (R : Register (space tm) ↪ κ) :
    Command κ (Symbol d k) :=
  LoopPrinter.bind (addresses tm) (fun s => R (source s)) (fun f => R (.field f))
    (fun i => R (.work i)) (branch d k R)

def program (d k : ℕ) (tm : MultiTapeTM K Bool S) (R : Register (space tm) ↪ κ) :
    Command κ (Symbol d k) :=
  forIndices (R .wires) (R .remaining) (R .index) (R .scratch) (body d k tm R)

theorem exec_body [DecidableEq κ] (d k : ℕ) (tm : MultiTapeTM K Bool S)
    (R : Register (space tm) ↪ κ) (u : Values κ) (m T B : ℕ) (i : Fin (wireCount K S m T))
    (hu : (u ∘ (fun s => R (source s))) = input m T i.val)
    (hf : ∀ f, u (R (.field f)) = 0) (hw : ∀ j, u (R (.work j)) = 0)
    (hl : u (R .loop) = 0) (hs : u (R .scratch) = 0) (hz : u (R .selector) = 0) :
    ∃ xs, Exec (body d k tm R) u xs u ∧
      xs.filter Op.active = rowCodes (GateRow.rows (circuit tm m T) B d k i) ∧
      xs.length ≤ LoopPrinter.iterationCost (LoopPrinter.bindTime (addresses tm))
        (m + T + wireCount K S m T + B) := by
  let M := m + T + wireCount K S m T + B
  refine LoopPrinter.exec_bind (addresses tm) (fun s => R (source s))
    (fun f => R (.field f)) (fun j => R (.work j)) (branch d k R) u M
    (2 + 100000 * (M + 1)) _ ?_ ?_ ?_ ?_ ?_ hf hw ?_ ?_
  · intro a b h
    exact Register.field.inj (R.injective h)
  · intro a b h
    exact Register.work.inj (R.injective h)
  · intro s j h
    cases s <;> cases R.injective h
  · intro s j h
    cases s <;> cases R.injective h
  · intro j f h
    cases R.injective h
  · intro s
    apply (congrFun hu s).trans_le
    have := i.isLt
    cases s <;> simp only [input, M] <;> omega
  · intro v hv hrest
    apply exec_branch d k tm R v m T B i
    · rw [hu] at hv
      exact hv
    · exact (hrest _ (fun j h => by cases R.injective h)).trans hl
    · exact (hrest _ (fun j h => by cases R.injective h)).trans hs
    · exact (hrest _ (fun j h => by cases R.injective h)).trans hz

/-- The gate printer emits exactly the gate section of the finite list, in order.
Only the tableau machine and the register allocation are fixed in the program. -/
theorem exec_program [DecidableEq κ] (d k : ℕ) (tm : MultiTapeTM K Bool S)
    (R : Register (space tm) ↪ κ) (v : Values κ) (m T B : ℕ)
    (hv : Ready R v m T (wireCount K S m T)) :
    ∃ xs, Exec (program d k tm R) v xs v ∧
      xs.filter Op.active = rowCodes ((SeedRows.gateRows (circuit tm m T) B).map
        (MatrixRender.seedRow (d := d) (k := k))) ∧
      xs.length ≤ budget tm (m + T + wireCount K S m T + B) := by
  let w := wireCount K S m T
  let tape (i : Fin w) := rowCodes (GateRow.rows (circuit tm m T) B d k i)
  let ts (j : ℕ) := if h : j < w then tape ⟨j,h⟩ else []
  let M := m + T + w + B
  let C := LoopPrinter.iterationCost (LoopPrinter.bindTime (addresses tm)) M
  have hcount : v (R .wires) = w := hv .wires
  have hstep : ∀ j < v (R .wires),
      let u := setReg (setReg v (R .index) j) (R .remaining) (v (R .wires) - (j + 1))
      ∃ xs, Exec (body d k tm R) u xs u ∧ xs.filter Op.active = ts j ∧ xs.length ≤ C := by
    intro j hj u
    rw [hcount] at hj
    rw [show ts j = tape ⟨j,hj⟩ by simp [ts, hj]]
    apply exec_body d k tm R u m T B ⟨j, hj⟩
    · funext s
      cases s <;> simp [u, source, setReg, R.injective.eq_iff, hv _, initial, input]
    · intro f
      simp [u, setReg, R.injective.eq_iff, hv _, initial]
    · intro j
      simp [u, setReg, R.injective.eq_iff, hv _, initial]
    · simp [u, setReg, R.injective.eq_iff, hv _, initial]
    · simp [u, setReg, R.injective.eq_iff, hv _, initial]
    · simp [u, setReg, R.injective.eq_iff, hv _, initial]
  obtain ⟨xs, he, ht, hlen⟩ :=
    exec_forIndices (count := R .wires) (remaining := R .remaining)
      (index := R .index) (scratch := R .scratch)
      (by simp [R.injective.eq_iff]) (by simp [R.injective.eq_iff])
      (by simp [R.injective.eq_iff]) (by simp [R.injective.eq_iff])
      (body d k tm R) v (hv .remaining) (hv .index) (hv .scratch) ts C hstep
  rw [hcount] at ht hlen
  rw [GateRow.rowCodes_eq]
  refine ⟨xs, he, ht.trans (LoopPrinter.range_tape tape), hlen.trans ?_⟩
  change w * (C + 8) + 4 ≤ M * (C + 8) + 4
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by dsimp [M]; omega)) 4

end

end Networks.SeedGatePrinter

#print axioms Networks.SeedGatePrinter.budget_polynomial
#print axioms Networks.SeedGatePrinter.exec_program
