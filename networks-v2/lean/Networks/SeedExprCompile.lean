import Networks.SeedExprCompileOps

/-! Compile fixed natural arithmetic expressions to counter commands. -/

namespace Networks.SeedExprCompile

open Networks.SeedArith (Expr)
open Networks.MatrixCompile (Command)
open Networks.MatrixCompile.Command (Values Exec setReg)

variable {ι κ σ : Type} [DecidableEq κ]

private abbrev Code (κ σ : Type) := κ → (ℕ → κ) → Command κ σ

private def binary (op : BinOp) (a b : Code κ σ) : Code κ σ := fun dst work =>
  .seq (a (work 0) (tail work)) (.seq (b (work 1) (tail work)) (op.finish dst work))

private def conditional (c a b : Code κ σ) : Code κ σ := fun dst work =>
  .seq (c (work 0) (tail work))
    (SeedExprBranch.ifZero (work 0) (a dst (tail work)) (b dst (tail work)))

/-- Compile into an initially zero output register. -/
def evalZero (src : ι → κ) : Expr ι → Code κ σ
  | .var i => fun dst work => Command.copy (src i) dst (work 0)
  | .lit n => fun dst _ => Command.numeral dst n
  | .add a b => binary .add (evalZero src a) (evalZero src b)
  | .sub a b => binary .sub (evalZero src a) (evalZero src b)
  | .mul a b => binary .mul (evalZero src a) (evalZero src b)
  | .div a b => binary .div (evalZero src a) (evalZero src b)
  | .mod a b => binary .mod (evalZero src a) (evalZero src b)
  | .ifZero c a b => conditional (evalZero src c) (evalZero src a) (evalZero src b)

/-- Compile an assignment, clearing the destination before evaluating `e`. -/
def assign (src : ι → κ) (dst : κ) (work : ℕ → κ) (e : Expr ι) : Command κ σ :=
  .seq (Command.clear dst) (evalZero src e dst work)

private def Correct (src : ι → κ) (e : Expr ι) (c : Code κ σ) : Prop :=
  ∀ dst work v, Ready src dst work (scratchCount e) v → v dst = 0 →
  ∀ M, (∀ i, v (src i) ≤ M) →
    RunsWithin (c dst work) v (setReg v dst (e.eval (v ∘ src))) (evalTicks e M)

private theorem exec_binary (op : BinOp) (src : ι → κ) (a b : Expr ι)
    (ca cb : Code κ σ) (ha : Correct src a ca) (hb : Correct src b cb)
    (dst : κ) (work : ℕ → κ) (v : Values κ)
    (h : Ready src dst work (max (scratchCount a) (scratchCount b) + 6) v)
    (hDst : v dst = 0) (M : ℕ) (hInputs : ∀ i, v (src i) ≤ M) :
    RunsWithin (binary op ca cb dst work) v
      (setReg v dst (op.eval (a.eval (v ∘ src)) (b.eval (v ∘ src))))
      (evalTicks a M + (evalTicks b M + binaryTicks (valueBound a M) (valueBound b M))) := by
  have hA : scratchCount a + 6 ≤ max (scratchCount a) (scratchCount b) + 6 :=
    Nat.add_le_add_right (le_max_left _ _) _
  have hB : scratchCount b + 6 ≤ max (scratchCount a) (scratchCount b) + 6 :=
    Nat.add_le_add_right (le_max_right _ _) _
  let va := a.eval (v ∘ src)
  let vb := b.eval (v ∘ src)
  let v₀ := setReg v (work 0) va
  have hzero₀ : v (work 0) = 0 := h.work_zero 0 (by omega)
  have hw10 : work 1 ≠ work 0 := h.work_ne (i := 1) (j := 0) (by omega) (by omega) (by decide)
  have hzero₁ : v₀ (work 1) = 0 :=
    (Command.setReg_other _ hw10 _).trans (h.work_zero 1 (by omega))
  have hvars : v₀ ∘ src = v ∘ src := by
    funext i
    exact Command.setReg_other _ (h.source_work i 0 (by omega)) _
  have he₀ := ha (work 0) (tail work) v (h.tailSlot hA (by decide)) hzero₀ M hInputs
  have hInputs₀ (i : ι) : v₀ (src i) ≤ M :=
    (congrFun hvars i).le.trans (hInputs i)
  have he₁ := hb (work 1) (tail work) v₀ (h.tailSlotAfter hB (by decide) (by decide) va)
    hzero₁ M hInputs₀
  rw [hvars] at he₁
  have hfinish := op.exec_finish (σ := σ) h (by omega) hDst va vb (valueBound a M) (valueBound b M)
    (eval_le_valueBound a (v ∘ src) M hInputs) (eval_le_valueBound b (v ∘ src) M hInputs)
  exact he₀.seq (he₁.seq hfinish)

private theorem exec_conditional (src : ι → κ) (c a b : Expr ι) (cc ca cb : Code κ σ)
    (hc : Correct src c cc) (ha : Correct src a ca) (hb : Correct src b cb)
    (dst : κ) (work : ℕ → κ) (v : Values κ)
    (h : Ready src dst work (max (scratchCount c) (max (scratchCount a) (scratchCount b)) + 6) v)
    (hDst : v dst = 0) (M : ℕ) (hInputs : ∀ i, v (src i) ≤ M) :
    RunsWithin (conditional cc ca cb dst work) v (setReg v dst ((Expr.ifZero c a b).eval (v ∘ src)))
      (evalTicks (Expr.ifZero c a b) M) := by
  have hC : scratchCount c + 6 ≤ max (scratchCount c) (max (scratchCount a) (scratchCount b)) + 6 :=
    Nat.add_le_add_right (le_max_left _ _) _
  have hA : scratchCount a + 6 ≤ max (scratchCount c) (max (scratchCount a) (scratchCount b)) + 6 :=
    Nat.add_le_add_right ((le_max_left _ _).trans (le_max_right _ _)) _
  have hB : scratchCount b + 6 ≤ max (scratchCount c) (max (scratchCount a) (scratchCount b)) + 6 :=
    Nat.add_le_add_right ((le_max_right _ _).trans (le_max_right _ _)) _
  let vc := c.eval (v ∘ src)
  let v₀ := setReg v (work 0) vc
  have hzero : v (work 0) = 0 := h.work_zero 0 (by omega)
  have hv₀ : v₀ (work 0) = vc := Command.setReg_self _ _ _
  have hreset : setReg v₀ (work 0) 0 = v := by
    funext j
    by_cases hj : j = work 0 <;> simp [v₀, setReg, hj, hzero]
  have he₀ := hc (work 0) (tail work) v (h.tailSlot hC (by decide)) hzero M hInputs
  have htest : RunsWithin
      (if vc = 0 then ca dst (tail work) else cb dst (tail work)) v
      (setReg v dst ((Expr.ifZero c a b).eval (v ∘ src)))
      (evalTicks a M + evalTicks b M) := by
    by_cases ht : vc = 0
    · have he := ha dst (tail work) v (h.tailSame hA) hDst M hInputs
      simpa only [Expr.eval, ← show vc = c.eval (v ∘ src) from rfl, ite_eq_left ht] using
        he.le (Nat.le_add_right (evalTicks a M) (evalTicks b M))
    · have he := hb dst (tail work) v (h.tailSame hB) hDst M hInputs
      simpa only [Expr.eval, ← show vc = c.eval (v ∘ src) from rfl, ite_eq_right ht] using
        he.le (Nat.le_add_left (evalTicks b M) (evalTicks a M))
  obtain ⟨t, ht, hlen⟩ := htest
  rw [← hv₀, ← hreset] at ht
  have he := SeedExprBranch.exec_ifZero (work 0) (ca dst (tail work)) (cb dst (tail work)) v₀ ht
  rw [hv₀, ← List.replicate_add, hreset] at he
  have hvc : vc ≤ valueBound c M := eval_le_valueBound c (v ∘ src) M hInputs
  have htotal : vc + 1 + t ≤ valueBound c M + 1 + (evalTicks a M + evalTicks b M) := by omega
  exact he₀.seq (RunsWithin.of_exec he htotal)

private theorem evalZero_correct (src : ι → κ) (e : Expr ι) :
    Correct src e (evalZero (σ := σ) src e) := by
  induction e with
  | var i =>
    intro dst work v h hz M hInputs
    have hslot : 0 < scratchCount (Expr.var i) := by simp
    have he := Command.exec_copy (ι := σ) (h.source_dst i) (h.source_work i 0 hslot)
      (h.work_dst 0 hslot).symm v (h.work_zero 0 hslot)
    rw [hz, Nat.zero_add] at he
    exact RunsWithin.of_exec he (by have hi := hInputs i; simp only [evalTicks]; omega)
  | lit n =>
    intro dst work v _ hz M _
    have he := Command.exec_numeral (ι := σ) dst n v
    rw [hz, Nat.zero_add] at he
    exact RunsWithin.of_exec he le_rfl
  | add a b ha hb => exact exec_binary .add src a b _ _ ha hb
  | sub a b ha hb => exact exec_binary .sub src a b _ _ ha hb
  | mul a b ha hb => exact exec_binary .mul src a b _ _ ha hb
  | div a b ha hb => exact exec_binary .div src a b _ _ ha hb
  | mod a b ha hb => exact exec_binary .mod src a b _ _ ha hb
  | ifZero c a b hc ha hb => exact exec_conditional src c a b _ _ _ hc ha hb

/-- The compiler writes the expression value, restores every other register,
and emits only idle instructions within the polynomial time bound. -/
theorem exec_assign (src : ι → κ) (dst : κ) (work : ℕ → κ) (e : Expr ι) (v : Values κ)
    (h : Ready src dst work (scratchCount e) v) (M : ℕ) (hDst : v dst ≤ M)
    (hInputs : ∀ i, v (src i) ≤ M) :
    ∃ t, Exec (assign (σ := σ) src dst work e) v (List.replicate t .idle)
      (setReg v dst (e.eval (v ∘ src))) ∧ t ≤ timeBound e M := by
  let w := setReg v dst 0
  have hw : w dst = 0 := Command.setReg_self _ _ _
  have he := evalZero_correct (σ := σ) src e dst work w (h.setDst 0) hw M
    (fun i => (show w (src i) ≤ M by rw [show w (src i) = v (src i) from
      Command.setReg_other _ (h.source_dst i) _]; exact hInputs i))
  have hvars : w ∘ src = v ∘ src := by
    funext i
    exact Command.setReg_other _ (h.source_dst i) _
  have hfinal (x : ℕ) : setReg w dst x = setReg v dst x := by
    funext j
    by_cases hj : j = dst <;> simp [w, setReg, hj]
  rw [hvars, hfinal] at he
  exact (RunsWithin.of_exec (Command.exec_clear (ι := σ) dst v) (Nat.succ_le_succ hDst)).seq he

end Networks.SeedExprCompile
