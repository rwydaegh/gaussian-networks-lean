import Networks.MatrixCompileTape

/-! A fixed word format can include arbitrary powers whose exponents are
in integer counters. These macros emit each factor explicitly. -/

namespace Networks.MatrixCompile.Command

open Networks.MatrixProgram (Op termScript)

variable {κ ι : Type} [DecidableEq κ]

private theorem decrease_setReg (v : Values κ) (i : κ) (r : ℕ) :
    decrease (setReg v i (r+1)) i = setReg v i r := by
  funext j
  by_cases hj : j = i <;> simp [decrease, setReg, hj]

/-- Print a dynamic power, preserving both its exponent and all other
counters. The loop counter and scratch counter begin and finish at zero. -/
def emitPower (l : ι) (count loop scratch : κ) : Command κ ι :=
  forLoop count loop scratch (.emit (.letter l))

theorem exec_emitPower {count loop scratch : κ}
    (hcl : count ≠ loop) (hcs : count ≠ scratch) (hls : loop ≠ scratch)
    (l : ι) (v : Values κ) (hl : v loop = 0) (hs : v scratch = 0) :
    ∃ xs, Exec (emitPower l count loop scratch) v xs v ∧
      xs.filter Op.active = List.replicate (v count) (.letter l) ∧
      xs.length = 7*v count + 3 := by
  let V (r : ℕ) := setReg v loop r
  let tape : ℕ → List (Op ι) := fun _ => [.letter l]
  have hbody (r : ℕ) (_ : r < v count) :
      Exec (.emit (.letter l)) (decrease (V (r+1)) loop) (tape r) (V r) := by
    change Exec (.emit (.letter l)) (decrease (setReg v loop (r+1)) loop) [.letter l] (setReg v loop r)
    rw [decrease_setReg]
    exact .emit _ _
  have hV0 : V 0 = v := by
    change setReg v loop 0 = v
    rw [← hl, setReg_value]
  have h := exec_forLoop hcl hcs hls (.emit (.letter l)) v hl hs V tape rfl
    (by intro r _; simp [V]) hbody
  rw [hV0] at h
  refine ⟨_, h, ?_, ?_⟩
  · have hfilter (n : ℕ) : (loopTape tape n).filter Op.active = List.replicate n (.letter l) := by
      induction n with
      | zero => simp [loopTape, Op.active]
      | succ n ih =>
        change (.idle :: .letter l :: loopTape tape n).filter Op.active = _
        simp [List.filter_cons, Op.active, ih, List.replicate_succ]
    simp [Op.active, hfilter]
  · have hlen (n : ℕ) : (loopTape tape n).length = 2*n+1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [loopTape, List.length_cons, List.length_append, tape, List.length_nil, ih]
        omega
    simp [hlen]
    omega

/-- A fixed format can exponentiate a letter by a literal or counter. -/
inductive Exponent (κ : Type) where
  | literal (n : ℕ)
  | counter (i : κ)

def Exponent.value (v : Values κ) : Exponent κ → ℕ
  | .literal n => n
  | .counter i => v i

def Exponent.available (loop scratch : κ) : Exponent κ → Prop
  | .literal _ => True
  | .counter i => i ≠ loop ∧ i ≠ scratch

abbrev Block (κ ι : Type) := ι × Exponent κ

abbrev WordFormat (κ ι : Type) := List (Block κ ι)

abbrev RowFormat (κ ι : Type) := List (Bool × WordFormat κ ι)

def renderWord (v : Values κ) (f : WordFormat κ ι) : List ι :=
  f.flatMap fun p => List.replicate (p.2.value v) p.1

def renderRow (v : Values κ) (r : RowFormat κ ι) : SignedRow ι :=
  r.map fun p => (p.1, renderWord v p.2)

private def emitBlock (loop scratch : κ) : Block κ ι → Command κ ι
  | (l,.literal n) => emitList (List.replicate n (.letter l))
  | (l,.counter i) => emitPower l i loop scratch

def emitWord (loop scratch : κ) : WordFormat κ ι → Command κ ι
  | [] => .skip
  | p :: ps => .seq (emitBlock loop scratch p) (emitWord loop scratch ps)

def emitTerms (loop scratch : κ) : RowFormat κ ι → Command κ ι
  | [] => .skip
  | (neg,ls) :: ts =>
    .seq (emitWord loop scratch ls) (.seq (.emit (.term neg)) (emitTerms loop scratch ts))

def emitRow (loop scratch : κ) (r : RowFormat κ ι) : Command κ ι :=
  .seq (emitTerms loop scratch r) (.emit .clear)

private theorem exec_emitBlock {loop scratch : κ} (hls : loop ≠ scratch)
    (v : Values κ) (hl : v loop = 0) (hs : v scratch = 0)
    (p : Block κ ι) (hp : p.2.available loop scratch) :
    ∃ xs, Exec (emitBlock loop scratch p) v xs v ∧
      xs.filter Op.active = List.replicate (p.2.value v) (.letter p.1) ∧
      xs.length ≤ 7*p.2.value v+3 := by
  rcases p with ⟨l, n | i⟩
  · refine ⟨_, exec_emitList (List.replicate n (.letter l)) v, ?_, ?_⟩
    · simp [Exponent.value, Op.active]
    · simp [Exponent.value]; omega
  · obtain ⟨xs, he, hf, hl⟩ := exec_emitPower hp.1 hp.2 hls l v hl hs
    exact ⟨xs, he, hf, hl.le⟩

theorem exec_emitWord {loop scratch : κ} (hls : loop ≠ scratch) (v : Values κ)
    (hl : v loop = 0) (hs : v scratch = 0) (f : WordFormat κ ι)
    (hf : ∀ p ∈ f, p.2.available loop scratch) :
    ∃ xs, Exec (emitWord loop scratch f) v xs v ∧
      xs.filter Op.active = (renderWord v f).map Op.letter ∧
      xs.length ≤ 7*(renderWord v f).length+3*f.length := by
  induction f with
  | nil => exact ⟨[], Exec.skip _, rfl, by simp [renderWord]⟩
  | cons p ps ih =>
    obtain ⟨xs, hx, hxf, hxl⟩ := exec_emitBlock hls v hl hs p (hf p (by simp))
    obtain ⟨ys, hy, hyf, hyl⟩ := ih (fun q hq => hf q (by simp [hq]))
    refine ⟨xs ++ ys, hx.seq hy, ?_, ?_⟩
    · simp [renderWord, hxf, hyf]
    · simp only [List.length_append, renderWord, List.flatMap_cons, List.length_replicate,
        List.length_cons] at hxl hyl ⊢
      omega

theorem exec_emitTerms {loop scratch : κ} (hls : loop ≠ scratch) (v : Values κ)
    (hl : v loop = 0) (hs : v scratch = 0) (r : RowFormat κ ι)
    (hr : ∀ f ∈ r, ∀ p ∈ f.2, p.2.available loop scratch) :
    ∃ xs, Exec (emitTerms loop scratch r) v xs v ∧
      xs.filter Op.active = (renderRow v r).flatMap termScript ∧
      xs.length ≤ 7 * MatrixPrintWords.letters (renderRow v r) +
        3 * (r.map (fun p => p.2.length)).sum + r.length := by
  induction r with
  | nil => exact ⟨[], Exec.skip _, rfl, by simp [renderRow, MatrixPrintWords.letters]⟩
  | cons f fs ih =>
    obtain ⟨neg, f⟩ := f
    obtain ⟨xs, hx, hxf, hxl⟩ := exec_emitWord hls v hl hs f
      (fun p hp => hr (neg,f) (by simp) p hp)
    obtain ⟨ys, hy, hyf, hyl⟩ := ih (fun g hg => hr g (by simp [hg]))
    refine ⟨xs ++ [.term neg] ++ ys, ?_, ?_, ?_⟩
    · rw [List.append_assoc]
      exact hx.seq ((Exec.emit (.term neg) v).seq hy)
    · have hrow : renderRow v ((neg,f)::fs) =
          (neg,renderWord v f)::renderRow v fs := rfl
      rw [List.filter_append, List.filter_append, hxf, hrow, List.flatMap_cons, termScript]
      simp [hyf, List.filter_cons, Op.active, List.append_assoc]
    · simp only [MatrixPrintWords.letters, renderRow, List.length_append, List.length_cons,
        List.length_nil, List.map_cons, List.sum_cons] at *
      omega

/-- Print a row format and certify its active tape and a linear operation
count in the lengths of its rendered words. -/
theorem exec_emitRow {loop scratch : κ} (hls : loop ≠ scratch) (v : Values κ)
    (hl : v loop = 0) (hs : v scratch = 0) (r : RowFormat κ ι)
    (hr : ∀ f ∈ r, ∀ p ∈ f.2, p.2.available loop scratch) :
    ∃ xs, Exec (emitRow loop scratch r) v xs v ∧
      xs.filter Op.active = rowCode (renderRow v r) ∧
      xs.length ≤ 7 * MatrixPrintWords.letters (renderRow v r) +
        3 * (r.map (fun p => p.2.length)).sum + r.length + 1 := by
  obtain ⟨xs, hx, hf, ht⟩ := exec_emitTerms hls v hl hs r hr
  refine ⟨xs ++ [.clear], hx.seq (Exec.emit .clear v), ?_, ?_⟩
  · simp [rowCode, hf, Op.active]
  · simpa using Nat.add_le_add_right ht 1

end Networks.MatrixCompile.Command

#print axioms Networks.MatrixCompile.Command.exec_emitPower
#print axioms Networks.MatrixCompile.Command.exec_emitRow
