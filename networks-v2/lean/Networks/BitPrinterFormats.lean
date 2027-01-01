import Networks.MatrixCompileRange
import Networks.MatrixRenderSyntax

/-! A finite catalogue of signed rows with variable powers. -/

namespace Networks.BitPrinter

open MatrixCompile MatrixCompile.Command MatrixProgram MatrixPrinted

variable {a κ : Type} {d k : ℕ}

/-- An unmarked letter occurs once. A marked letter is repeated the number
of times stored in the register for its mark. -/
abbrev Pattern (a : Type) (d k : ℕ) := MatrixRender.Row (Symbol d k × Option a)

def expand (f : a → ℕ) (p : Pattern a d k) : MatrixRender.Row (Symbol d k) :=
  p.map fun z => (z.1, z.2.flatMap fun q => List.replicate (q.2.elim 1 f) q.1)

private def formatBlock (R : a → κ) (q : Symbol d k × Option a) : Block κ (Symbol d k) :=
  (q.1, q.2.elim (.literal 1) (fun i => .counter (R i)))

private def formatRow (R : a → κ) (p : Pattern a d k) : RowFormat κ (Symbol d k) :=
  p.map fun z => (z.1, z.2.map (formatBlock R))

def emitPatterns (R : a → κ) (loop scratch : κ) :
    List (Pattern a d k) → Command κ (Symbol d k)
  | [] => .skip
  | p :: ps => .seq (emitRow loop scratch (formatRow R p)) (emitPatterns R loop scratch ps)

private theorem format_available (R : a → κ) (loop scratch : κ)
    (hR : ∀ i, R i ≠ loop ∧ R i ≠ scratch) (p : Pattern a d k) :
    ∀ z ∈ formatRow R p, ∀ b ∈ z.2, b.2.available loop scratch := by
  intro z hz b hb
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
  obtain ⟨⟨x, mark⟩, _, rfl⟩ := List.mem_map.mp hb
  cases mark with
  | none => exact True.intro
  | some i => exact hR i

private theorem render_format (R : a → κ) (v : Values κ) (p : Pattern a d k) :
    renderRow v (formatRow R p) = expand (fun i => v (R i)) p := by
  have h (q : Symbol d k × Option a) :
      List.replicate ((formatBlock R q).2.value v) (formatBlock R q).1 =
      List.replicate (q.2.elim 1 (fun i => v (R i))) q.1 := by
    obtain ⟨x, mark⟩ := q
    cases mark <;> rfl
  simp only [formatRow, renderRow, renderWord, expand, List.map_map,
    List.flatMap_map, Function.comp_def, h]

private theorem word_bound (f : a → ℕ) {n : ℕ} (hf : ∀ i, f i ≤ n)
    (w : List (Symbol d k × Option a)) :
    (w.flatMap fun q => List.replicate (q.2.elim 1 f) q.1).length ≤ w.length * (n+2) := by
  induction w with
  | nil => simp
  | cons q w ih =>
    have h : q.2.elim 1 f ≤ n+2 := by
      cases q.2 with
      | none => exact Nat.succ_le_succ (Nat.zero_le _)
      | some i => exact (hf i).trans (Nat.le_add_right _ _)
    simp only [List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add ih h

private theorem expand_bound (f : a → ℕ) {n : ℕ} (hf : ∀ i, f i ≤ n)
    (p : Pattern a d k) :
    MatrixPrintWords.letters (expand f p) ≤ MatrixPrintWords.letters p * (n+2) := by
  induction p with
  | nil => simp [expand, MatrixPrintWords.letters]
  | cons z zs ih =>
    simp only [expand, MatrixPrintWords.letters, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
    exact Nat.add_le_add (word_bound f hf z.2) ih

/-- The operation bound is uniform in the register values. Its coefficient
depends only on the finite catalogue. All registers are restored. -/
theorem exec_emitPatterns [DecidableEq κ] (R : a → κ) (loop scratch : κ)
    (hls : loop ≠ scratch) (hR : ∀ i, R i ≠ loop ∧ R i ≠ scratch)
    (ps : List (Pattern a d k)) :
    ∃ C : ℕ, ∀ (v : Values κ) (n : ℕ), v loop = 0 → v scratch = 0 →
      (∀ i, v (R i) ≤ n) → ∃ xs, Exec (emitPatterns R loop scratch ps) v xs v ∧
        xs.filter Op.active = rowCodes (ps.map (expand (fun i => v (R i)))) ∧
        xs.length ≤ C * (n+2) := by
  induction ps with
  | nil => exact ⟨0, fun v _ _ _ _ => ⟨[], Exec.skip v, rfl, by simp⟩⟩
  | cons p ps ih =>
    obtain ⟨C, hC⟩ := ih
    let B := 3 * ((formatRow R p).map (fun z => z.2.length)).sum + (formatRow R p).length + 1
    refine ⟨7 * MatrixPrintWords.letters p + B + C, ?_⟩
    intro v n hl hs hv
    obtain ⟨xs, he, ht, hb⟩ :=
      exec_emitRow hls v hl hs (formatRow R p) (format_available R loop scratch hR p)
    rw [render_format] at ht hb
    obtain ⟨ys, he', ht', hb'⟩ := hC v n hl hs hv
    refine ⟨xs ++ ys, he.seq he', ?_, ?_⟩
    · rw [List.filter_append, ht, ht']
      simp only [rowCodes, List.map_cons, List.flatMap_cons]
    · rw [List.length_append, Nat.add_mul]
      apply Nat.add_le_add _ hb'
      have h := expand_bound (fun i => v (R i)) hv p
      have hB : B ≤ B * (n+2) := Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.add_mul, Nat.mul_assoc]
      dsimp only [B] at hB ⊢
      omega

end Networks.BitPrinter

#print axioms Networks.BitPrinter.exec_emitPatterns
