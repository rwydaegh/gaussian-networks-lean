import Networks.MatrixCompile

/-! Structured counter commands compiled to a finite control graph. The
execution relation records idle computation ticks as well as output ticks. -/

namespace Networks.MatrixCompile

open Networks.MatrixProgram (Op)

variable {Q κ ι : Type}

namespace CounterProgram

inductive Runs (p : CounterProgram Q κ ι) [DecidableEq κ] :
    Configuration Q κ → List (Op ι) → Configuration Q κ → Prop
  | nil (c) : Runs p c [] c
  | cons {c d xs} : Runs p (p.step c) xs d →
      Runs p c ((p.instruction c.state).output :: xs) d

variable [DecidableEq κ] {p : CounterProgram Q κ ι}

theorem Runs.append {a b c : Configuration Q κ} {xs ys : List (Op ι)}
    (h : p.Runs a xs b) (g : p.Runs b ys c) : p.Runs a (xs ++ ys) c := by
  induction h with
  | nil => exact g
  | cons h ih => exact Runs.cons (ih g)

theorem Runs.of_step {a b : Configuration Q κ} {op : Op ι}
    (hstep : p.step a = b) (hout : (p.instruction a.state).output = op) :
    p.Runs a [op] b := by
  subst b op
  exact Runs.cons (Runs.nil _)

theorem Runs.read {a b : Configuration Q κ} {xs : List (Op ι)}
    (h : p.Runs a xs b) (n s : ℕ) (hs : p.run n s = a) :
    p.run n (s + xs.length) = b ∧
      ∀ i (hi : i < xs.length), p.output n (s+i) = xs[i] := by
  induction h generalizing s with
  | nil =>
    refine ⟨by simpa using hs, ?_⟩
    simp
  | @cons a b xs h ih =>
    have hs' : p.run n (s+1) = p.step a := by rw [run.eq_2, hs]
    obtain ⟨hr, hout⟩ := ih (s+1) hs'
    constructor
    · rw [List.length_cons, show s + (xs.length + 1) = s + 1 + xs.length by omega]
      exact hr
    · intro i hi
      cases i with
      | zero => simp [output, hs]
      | succ i =>
        rw [show s + (i+1) = s+1+i by omega, List.getElem_cons_succ]
        exact hout i (by simpa using hi)

end CounterProgram

/-- All resource changes are unit operations after compilation. The nonzero
branch of `testDec` and every entry into a `whileDec` body consume one unit. -/
inductive Command (κ ι : Type) where
  | skip
  | emit (op : Op ι)
  | inc (reg : κ)
  | seq (first second : Command κ ι)
  | testDec (reg : κ) (zero positive : Command κ ι)
  | whileDec (reg : κ) (body : Command κ ι)

namespace Command

abbrev Values (κ : Type) := κ → ℕ

def increase [DecidableEq κ] (v : Values κ) (i : κ) : Values κ :=
  fun j => if j = i then v j + 1 else v j

def decrease [DecidableEq κ] (v : Values κ) (i : κ) : Values κ :=
  fun j => if j = i then v j - 1 else v j

inductive Exec [DecidableEq κ] : Command κ ι → Values κ → List (Op ι) → Values κ → Prop
  | skip (v) : Exec .skip v [] v
  | emit (op) (v) : Exec (.emit op) v [op] v
  | inc (i) (v) : Exec (.inc i) v [.idle] (increase v i)
  | seq {a b v w z xs ys} : Exec a v xs w → Exec b w ys z →
      Exec (.seq a b) v (xs ++ ys) z
  | testZero {i a b v w xs} :
      v i = 0 → Exec a v xs w → Exec (.testDec i a b) v (.idle :: xs) w
  | testPos {i a b v w xs} :
      0 < v i → Exec b (decrease v i) xs w → Exec (.testDec i a b) v (.idle :: xs) w
  | whileZero {i a v} :
      v i = 0 → Exec (.whileDec i a) v [.idle] v
  | whilePos {i a v w z xs ys} :
      0 < v i → Exec a (decrease v i) xs w → Exec (.whileDec i a) w ys z →
      Exec (.whileDec i a) v (.idle :: (xs ++ ys)) z

/-- A control location is attached to each primitive operation or test. -/
def State : Command κ ι → Type
  | .skip => Empty
  | .emit _ => Unit
  | .inc _ => Unit
  | .seq a b => State a ⊕ State b
  | .testDec _ a b => Unit ⊕ (State a ⊕ State b)
  | .whileDec _ a => Unit ⊕ State a

@[instance_reducible] private def stateFintype : (c : Command κ ι) → Fintype c.State
  | .skip => inferInstanceAs (Fintype Empty)
  | .emit _ => inferInstanceAs (Fintype Unit)
  | .inc _ => inferInstanceAs (Fintype Unit)
  | .seq a b =>
    letI := stateFintype a
    letI := stateFintype b
    inferInstanceAs (Fintype (State a ⊕ State b))
  | .testDec _ a b =>
    letI := stateFintype a
    letI := stateFintype b
    inferInstanceAs (Fintype (Unit ⊕ (State a ⊕ State b)))
  | .whileDec _ a =>
    letI := stateFintype a
    inferInstanceAs (Fintype (Unit ⊕ State a))

instance (c : Command κ ι) : Fintype c.State := stateFintype c

def start : (c : Command κ ι) → (c.State → Q) → Q → Q
  | .skip, _, exit => exit
  | .emit _, inj, _ => inj ()
  | .inc _, inj, _ => inj ()
  | .seq a b, inj, exit =>
    a.start (fun s => inj (.inl s)) (b.start (fun s => inj (.inr s)) exit)
  | .testDec _ _ _, inj, _ => inj (.inl ())
  | .whileDec _ _, inj, _ => inj (.inl ())

def instruction : (c : Command κ ι) → (c.State → Q) → Q → c.State → Instruction Q κ ι
  | .skip, _, _, s => s.elim
  | .emit op, _, exit, _ => .emit op exit
  | .inc i, _, exit, _ => .inc i exit
  | .seq a b, inj, exit, .inl s =>
    a.instruction (fun t => inj (.inl t)) (b.start (fun t => inj (.inr t)) exit) s
  | .seq _ b, inj, exit, .inr s =>
    b.instruction (fun t => inj (.inr t)) exit s
  | .testDec i a b, inj, exit, .inl _ =>
    .testDec i (a.start (fun t => inj (.inr (.inl t))) exit)
      (b.start (fun t => inj (.inr (.inr t))) exit)
  | .testDec _ a _, inj, exit, .inr (.inl s) =>
    a.instruction (fun t => inj (.inr (.inl t))) exit s
  | .testDec _ _ b, inj, exit, .inr (.inr s) =>
    b.instruction (fun t => inj (.inr (.inr t))) exit s
  | .whileDec i a, inj, exit, .inl _ =>
    .testDec i exit (a.start (fun t => inj (.inr t)) (inj (.inl ())))
  | .whileDec _ a, inj, _, .inr s =>
    a.instruction (fun t => inj (.inr t)) (inj (.inl ())) s

section CompileProof

variable [DecidableEq κ] {p : CounterProgram Q κ ι} {q r s : Q} {i : κ}

private theorem tickEmit {op : Op ι} (h : p.instruction q = .emit op r) (v : Values κ) :
    p.Runs ⟨q,v⟩ [op] ⟨r,v⟩ := by
  apply CounterProgram.Runs.of_step
  · simp [CounterProgram.step, h, Instruction.next, Instruction.delta]
  · simp [h, Instruction.output]

private theorem tickInc (h : p.instruction q = .inc i r) (v : Values κ) :
    p.Runs ⟨q,v⟩ [.idle] ⟨r,increase v i⟩ := by
  apply CounterProgram.Runs.of_step
  · simp only [CounterProgram.step, h, Instruction.next, Configuration.mk.injEq, true_and]
    funext j
    by_cases hj : j = i <;> simp [increase, Instruction.delta, hj]
  · simp [h, Instruction.output]

private theorem tickZero (h : p.instruction q = .testDec i r s) {v : Values κ} (hv : v i = 0) :
    p.Runs ⟨q,v⟩ [.idle] ⟨r,v⟩ := by
  apply CounterProgram.Runs.of_step
  · simp [CounterProgram.step, h, Instruction.branch, Instruction.test, hv,
      Instruction.next, Instruction.delta]
  · simp [h, Instruction.output]

private theorem tickPos (h : p.instruction q = .testDec i r s) {v : Values κ} (hv : 0 < v i) :
    p.Runs ⟨q,v⟩ [.idle] ⟨s,decrease v i⟩ := by
  apply CounterProgram.Runs.of_step
  · simp only [CounterProgram.step, h, Instruction.branch, Instruction.test,
      Nat.ne_of_gt hv, decide_false, Instruction.next, Bool.false_eq_true, ite_false,
      Configuration.mk.injEq, true_and]
    funext j
    by_cases hj : j = i
    · subst j
      simp only [decrease, Instruction.delta, ite_true]
      omega
    · simp [decrease, Instruction.delta, hj]
  · simp [h, Instruction.output]

/-- Linking a command against an exit label preserves its complete finite
trace, including the state and values at the exit. -/
theorem Exec.compiles {c : Command κ ι} {v w : Values κ} {xs : List (Op ι)}
    (h : Exec c v xs w) (inj : c.State → Q) (exit : Q)
    (hp : ∀ s, p.instruction (inj s) = c.instruction inj exit s) :
    p.Runs ⟨c.start inj exit,v⟩ xs ⟨exit,w⟩ := by
  induction h generalizing exit with
  | skip => exact .nil _
  | emit op v => exact tickEmit (hp ()) v
  | inc i v => exact tickInc (hp ()) v
  | seq ha hb ia ib =>
    exact (ia _ _ (fun s => hp (.inl s))).append (ib _ _ (fun s => hp (.inr s)))
  | testZero hv ha ia =>
    exact (tickZero (hp (.inl ())) hv).append (ia _ _ (fun s => hp (.inr (.inl s))))
  | testPos hv hb ib =>
    exact (tickPos (hp (.inl ())) hv).append (ib _ _ (fun s => hp (.inr (.inr s))))
  | whileZero hv => exact tickZero (hp (.inl ())) hv
  | whilePos hv ha hw ia iw =>
    exact (tickPos (hp (.inl ())) hv).append
      ((ia _ _ (fun s => hp (.inr s))).append (iw _ _ hp))

end CompileProof

/-- The extra location is an idle self-loop, so a finished execution
can be stored through the rest of the matrix clock period. -/
def compile (c : Command κ ι) (input : κ) : CounterProgram (Option c.State) κ ι where
  init := c.start some none
  input := input
  instruction
    | none => .emit .idle none
    | some s => c.instruction some none s

/-- Execution of the structured command gives the output prefix and stop
time of one fixed finite counter program on unary input. -/
theorem Exec.compile_run [DecidableEq κ] {c : Command κ ι} {input : κ} {n : ℕ}
    {xs : List (Op ι)} {w : Values κ}
    (h : Exec c ((c.compile input).inputValue n) xs w) :
    (c.compile input).Stops n xs.length ∧
      (∀ i (hi : i < xs.length), (c.compile input).output n i = xs[i]) ∧
      ((c.compile input).run n xs.length).value = w := by
  have hr := h.compiles (p := c.compile input) some none (fun _ => rfl)
  obtain ⟨he, ht⟩ := hr.read n 0 rfl
  simp only [Nat.zero_add] at he ht
  refine ⟨?_, ht, congrArg Configuration.value he⟩
  unfold CounterProgram.Stops
  rw [he]
  rfl

end Command

end Networks.MatrixCompile

#print axioms Networks.MatrixCompile.Command.Exec.compile_run
