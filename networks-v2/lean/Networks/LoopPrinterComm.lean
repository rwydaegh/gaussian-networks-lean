import Networks.LoopPrinterAddress
import Networks.SeedExprCompileCore
import Networks.MatrixCompileSeedRow

/-! All ordered pairs of tableau wires are traversed in row-major order.
The two cursors share a scratch counter and each holds its own translated address. -/

namespace Networks.LoopPrinter.Comm

open MatrixCompile MatrixCompile.Command SeedRows
open MatrixProgram (Op)
open MatrixPrinted (Symbol)

inductive Register where
  | width | wires
  | remaining (side : Bool)
  | index (side : Bool)
  | addr (side : Bool)
  | power | scratch
  deriving Fintype, DecidableEq

def initial (m w : ℕ) : Register → ℕ
  | .width => m
  | .wires => w
  | _ => 0

variable {κ σ : Type}

def Ready (R : Register ↪ κ) (v : Values κ) (m w : ℕ) : Prop :=
  ∀ r, v (R r) = initial m w r

private def eachWire (R : Register ↪ κ) (side : Bool) (body : Command κ σ) : Command κ σ :=
  let addr := R (.addr side)
  let index := R (.index side)
  forIndices (R .wires) (R (.remaining side)) index (R .scratch)
    (.seq (copy (R .width) addr (R .scratch))
      (.seq (copy index addr (R .scratch)) (.seq body (.clear addr))))

private def pattern (R : Register ↪ κ) : SignedRow κ :=
  [(false, [R (.addr true), R (.addr false)]), (true, [R (.addr false), R (.addr true)])]

/-- Each execution of the inner body emits one commutator with its two words. -/
def program (d k : ℕ) (R : Register ↪ κ) : Command κ (Symbol d k) :=
  eachWire R false (eachWire R true (SeedRow.emit d k (R .power) (R .scratch) (pattern R)))

private def loopCost (M C : ℕ) := M * (C + 6*M + 13) + 4

def budget (M : ℕ) : ℕ :=
  loopCost M (loopCost M (100 * (M + 1)))

theorem budget_polynomial : ∃ C q : ℕ, ∀ M, budget M ≤ C*(M+1)^q := by
  open SeedExprCompile.PolynomialBound in
    have step {f : ℕ → ℕ} (h : SeedExprCompile.PolynomialBound f) :
        SeedExprCompile.PolynomialBound (fun M => loopCost M (f M)) :=
      (identity.mul ((h.add ((const 6).mul identity)).add (const 13))).add (const 4)
    exact step (step ((const 100).mul (identity.add (const 1))))

variable [DecidableEq κ]

private theorem overwrite (v : Values κ) (a : κ) (s t : ℕ) :
    setReg (setReg v a s) a t = setReg v a t := by
  funext i
  by_cases hi : i = a <;> simp [setReg, hi]

/-- Translate the index to an address by adding the pin count. The other cursor's
registers only occur among the preserved values, so the loop can be nested. -/
private theorem exec_eachWire (R : Register ↪ κ) (side : Bool) (body : Command κ σ)
    (v : Values κ) (m w C : ℕ) (tape : Fin w → List (Op σ))
    (hm : v (R .width) = m) (hw : v (R .wires) = w)
    (hr : v (R (.remaining side)) = 0) (hi : v (R (.index side)) = 0)
    (ha : v (R (.addr side)) = 0) (hs : v (R .scratch) = 0)
    (hbody : ∀ (i : Fin w) (u : Values κ), u (R (.addr side)) = m + i.val →
      (∀ r : Register, r ≠ .remaining side → r ≠ .index side → r ≠ .addr side →
        u (R r) = v (R r)) →
      ∃ xs, Exec body u xs u ∧ xs.filter Op.active = tape i ∧ xs.length ≤ C) :
    ∃ xs, Exec (eachWire R side body) v xs v ∧
      xs.filter Op.active = (List.finRange w).flatMap tape ∧ xs.length ≤ loopCost (m + w) C := by
  let addr := R (.addr side)
  let idx := R (.index side)
  let scratch := R .scratch
  let cmd : Command κ σ := .seq (copy (R .width) addr scratch)
    (.seq (copy idx addr scratch) (.seq body (.clear addr)))
  let ts (i : ℕ) := if h : i < w then tape ⟨i,h⟩ else []
  have hstep : ∀ i < v (R .wires),
      let u := setReg (setReg v idx i) (R (.remaining side)) (v (R .wires) - (i+1))
      ∃ xs, Exec cmd u xs u ∧ xs.filter Op.active = ts i ∧ xs.length ≤ C + 6*(m+w) + 5 := by
    intro i hit u
    rw [hw] at hit
    have hua : u addr = 0 := by simp [u, addr, idx, setReg, R.injective.eq_iff, ha]
    have hum : u (R .width) = m := by simp [u, idx, setReg, R.injective.eq_iff, hm]
    have hui : u idx = i := by simp [u, idx, setReg, R.injective.eq_iff]
    have hus : u scratch = 0 := by simp [u, scratch, idx, setReg, R.injective.eq_iff, hs]
    have hds : addr ≠ scratch := by simp [addr, scratch, R.injective.eq_iff]
    have hia : idx ≠ addr := by simp [addr, idx, R.injective.eq_iff]
    have hfirst := exec_copy (ι := σ) (src := R .width)
      (by simp [addr, R.injective.eq_iff]) (by simp [scratch, R.injective.eq_iff]) hds u hus
    rw [hua, zero_add, hum] at hfirst
    have hsecond := exec_copy (ι := σ) hia (by simp [idx, scratch, R.injective.eq_iff])
      hds (setReg u addr m) (by simp [Ne.symm hds, hus])
    rw [setReg_other _ hia, hui, setReg_self, overwrite] at hsecond
    obtain ⟨xs, he, ht, hlen⟩ := hbody ⟨i, hit⟩ (setReg u addr (m+i)) (by simp [addr])
      (by
        intro r hr hi ha
        simp [addr, u, idx, setReg, R.injective.eq_iff, hr, hi, ha])
    have hclear := exec_clear (ι := σ) addr (setReg u addr (m+i))
    have hend : setReg u addr 0 = u := by rw [← hua, setReg_value]
    rw [setReg_self, overwrite, hend] at hclear
    refine ⟨_, hfirst.seq (hsecond.seq (he.seq hclear)), ?_, ?_⟩
    · simp [ht, ts, hit, Op.active]
    · simp only [List.length_append, List.length_replicate]
      omega
  obtain ⟨xs, he, ht, hlen⟩ :=
    exec_forIndices (count := R .wires) (remaining := R (.remaining side))
      (index := R (.index side)) (scratch := R .scratch)
      (by simp [R.injective.eq_iff]) (by simp [R.injective.eq_iff])
      (by simp [R.injective.eq_iff]) (by simp [R.injective.eq_iff])
      cmd v hr hi hs ts (C + 6*(m+w) + 5) hstep
  rw [hw] at ht hlen
  refine ⟨xs, he, ht.trans (range_tape tape), hlen.trans ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) 4

private theorem exec_pair (d k : ℕ) (R : Register ↪ κ) (v : Values κ)
    (m w B : ℕ) (i j : Fin w)
    (hi : v (R (.addr false)) = m + i.val) (hj : v (R (.addr true)) = m + j.val)
    (hp : v (R .power) = 0) (hs : v (R .scratch) = 0) :
    ∃ xs, Exec (SeedRow.emit d k (R .power) (R .scratch) (pattern R)) v xs v ∧
      xs.filter Op.active = rowCode (MatrixRender.seedRow (commRow m B i j)) ∧
      xs.length ≤ 100 * (m + w + 1) := by
  have hadd : ∀ t ∈ pattern R, ∀ a ∈ t.2,
      a ≠ R .power ∧ a ≠ R .scratch ∧ v a ≤ m + w := by
    have hi' := Nat.add_le_add_left i.isLt.le m
    have hj' := Nat.add_le_add_left j.isLt.le m
    simp [pattern, R.injective.eq_iff, hi, hj, hi', hj']
  have hdeg : ∀ t ∈ pattern R, t.2.length ≤ 2 := by simp [pattern]
  obtain ⟨xs, he, ht, hlen⟩ :=
    SeedRow.exec_emit d k (by simp [R.injective.eq_iff]) v hp hs (pattern R) (m + w) 2 hadd hdeg
  refine ⟨xs, he, ?_, ?_⟩
  · have hrow : SeedRow.rendered d k v (pattern R) =
        MatrixRender.seedRow (commRow m B i j) := by
      simp only [pattern, SeedRow.rendered, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, hi, hj]
      rfl
    rwa [hrow] at ht
  · rw [show (pattern R).length = 2 from rfl] at hlen
    omega

/-- Print the full square of ordered pairs, including the diagonal, with no change
to the register file. The same program works for every sign-variable bound. -/
theorem exec_program (d k : ℕ) (R : Register ↪ κ) (v : Values κ) (m w B : ℕ)
    (hv : Ready R v m w) :
    ∃ xs, Exec (program d k R) v xs v ∧
      xs.filter Op.active = rowCodes ((commRows m w B).map (MatrixRender.seedRow (d:=d) (k:=k))) ∧
      xs.length ≤ budget (m+w) := by
  let tape (i j : Fin w) := rowCode (MatrixRender.seedRow (d:=d) (k:=k) (commRow m B i j))
  have hrows : rowCodes ((commRows m w B).map (MatrixRender.seedRow (d:=d) (k:=k))) =
      (List.finRange w).flatMap (fun i => (List.finRange w).flatMap (tape i)) := by
    simp only [tape, rowCodes, commRows, List.map_flatMap, List.flatMap_assoc, List.flatMap_map]
  rw [hrows]
  unfold program
  refine exec_eachWire R false _ v m w (loopCost (m+w) (100*(m+w+1))) _
    (hv .width) (hv .wires) (hv _) (hv _) (hv _) (hv .scratch) ?_
  intro i u hi hu
  have hpres (r : Register) (hr : r ≠ .remaining false) (hx : r ≠ .index false)
      (ha : r ≠ .addr false) : u (R r) = initial m w r :=
    (hu r hr hx ha).trans (hv r)
  refine exec_eachWire R true _ u m w (100*(m+w+1)) (tape i)
    (hpres .width (by decide) (by decide) (by decide))
    (hpres .wires (by decide) (by decide) (by decide))
    (hpres (.remaining true) (by decide) (by decide) (by decide))
    (hpres (.index true) (by decide) (by decide) (by decide))
    (hpres (.addr true) (by decide) (by decide) (by decide))
    (hpres .scratch (by decide) (by decide) (by decide)) ?_
  intro j z hj hz
  exact exec_pair d k R z m w B i j
    ((hz (.addr false) (by decide) (by decide) (by decide)).trans hi) hj
    ((hz .power (by decide) (by decide) (by decide)).trans
      (hpres .power (by decide) (by decide) (by decide)))
    ((hz .scratch (by decide) (by decide) (by decide)).trans
      (hpres .scratch (by decide) (by decide) (by decide)))

end Networks.LoopPrinter.Comm

#print axioms Networks.LoopPrinter.Comm.exec_program
#print axioms Networks.LoopPrinter.Comm.budget_polynomial
