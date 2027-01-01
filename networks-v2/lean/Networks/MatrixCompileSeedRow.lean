import Networks.MatrixCompileRows
import Networks.MatrixRenderSyntax

/-! A bounded-arity seed polynomial has a fixed signed pattern. Reading
its variable addresses from registers replaces each occurrence by the
packed slot word. -/

namespace Networks.MatrixCompile.SeedRow

open Networks.MatrixProgram (Op)
open Networks.MatrixPrinted (Symbol)
open Networks.MatrixRender (slotWord seedRow)
open Command

variable {κ : Type}

private def slotFormat (d k : ℕ) (i : κ) : WordFormat κ (Symbol d k) :=
  [(.J,.counter i), (.D,.literal 1), (.Ja,.counter i)]

def format (d k : ℕ) (p : SignedRow κ) : RowFormat κ (Symbol d k) :=
  p.map fun f => (f.1, (.E,.literal 1) :: f.2.flatMap (slotFormat d k))

def rendered (d k : ℕ) (v : Values κ) (p : SignedRow κ) : SignedRow (Symbol d k) :=
  p.map fun f => (f.1, .E :: f.2.flatMap fun i => slotWord (v i))

def emit (d k : ℕ) (loop scratch : κ) (p : SignedRow κ) : Command κ (Symbol d k) :=
  emitRow loop scratch (format d k p)

private theorem renderWord_append {ι : Type} (v : Values κ) (a b : WordFormat κ ι) :
    renderWord v (a ++ b) = renderWord v a ++ renderWord v b := by
  simp [renderWord]

private theorem renderWord_flatMap (d k : ℕ) (v : Values κ) (w : List κ) :
    renderWord v (w.flatMap (slotFormat d k)) = w.flatMap (fun i => slotWord (v i)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons, List.flatMap_cons, renderWord_append, ih]
    simp [slotFormat, renderWord, Exponent.value, slotWord]

theorem render_format (d k : ℕ) (v : Values κ) (p : SignedRow κ) :
    renderRow v (format d k p) = rendered d k v p := by
  unfold renderRow format rendered
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  change (t.1, .E :: renderWord v (t.2.flatMap (slotFormat d k))) = _
  rw [renderWord_flatMap]

private theorem substitute_word {d k L : ℕ} (v : Values κ) (w : List κ) (addr : κ → Fin L)
    (haddr : ∀ i ∈ w, (addr i).val = v i) :
    w.flatMap (fun i => slotWord (d := d) (k := k) (v i)) =
      (w.map addr).flatMap (fun i => slotWord i.val) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.flatMap_cons, List.map_cons]
    rw [haddr i (by simp), ih (fun i hi => haddr i (by simp [hi]))]

/-- The semantic row agrees with the seed row after replacing placeholder
registers by their actual finite slot addresses. -/
theorem rendered_eq_seedRow {d k L : ℕ} (v : Values κ) (p : SignedRow κ)
    (addr : κ → Fin L) (haddr : ∀ t ∈ p, ∀ i ∈ t.2, (addr i).val = v i) :
    rendered d k v p = seedRow (p.map fun t => (t.1,t.2.map addr)) := by
  unfold rendered seedRow
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_apply, Prod.mk.injEq, true_and, List.cons.injEq]
  exact substitute_word v t.2 addr (haddr t ht)

private theorem sum_bound {α : Type} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) :
    (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))).trans_eq (Nat.add_comm _ _)

private theorem flatMap_length_bound {α β : Type} (xs : List α) (f : α → List β) (B : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  rw [List.length_flatMap]
  exact sum_bound xs (fun x => (f x).length) B h

variable [DecidableEq κ]

/-- Print the selected seed pattern using a slot address in each involved
register. Runtime is bounded by the fixed template size and the largest
address in use. -/
theorem exec_emit (d k : ℕ) {loop scratch : κ} (hls : loop ≠ scratch)
    (v : Values κ) (hl : v loop = 0) (hs : v scratch = 0)
    (p : SignedRow κ) (B D : ℕ)
    (haddr : ∀ t ∈ p, ∀ i ∈ t.2, i ≠ loop ∧ i ≠ scratch ∧ v i ≤ B)
    (hdeg : ∀ t ∈ p, t.2.length ≤ D) :
    ∃ xs, Exec (emit d k loop scratch p) v xs v ∧
      xs.filter Op.active = rowCode (rendered d k v p) ∧
      xs.length ≤ p.length * (7*(1+D*(2*B+1)) + 3*(1+3*D) + 1)+1 := by
  have havail : ∀ f ∈ format d k p, ∀ b ∈ f.2, b.2.available loop scratch := by
    intro f hf b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    rcases List.mem_cons.mp hb with rfl | hb
    · trivial
    · obtain ⟨i, hi, hbi⟩ := List.mem_flatMap.mp hb
      rcases haddr t ht i hi with ⟨hit, his, _⟩
      simp only [slotFormat, List.mem_cons, List.mem_nil_iff, or_false] at hbi
      rcases hbi with rfl | rfl | rfl <;> simp [Exponent.available, hit, his]
  obtain ⟨xs, he, hf, hlen⟩ := exec_emitRow hls v hl hs (format d k p) havail
  rw [render_format] at hf hlen
  refine ⟨xs, he, hf, ?_⟩
  have hletters : MatrixPrintWords.letters (rendered d k v p) ≤
      p.length * (1+D*(2*B+1)) := by
    simp only [MatrixPrintWords.letters, rendered, List.map_map]
    apply sum_bound
    intro t ht
    have h := flatMap_length_bound t.2 (fun i => (slotWord (v i) : List (Symbol d k))) (2*B+1)
      (fun i hi => by
        have hle := (haddr t ht i hi).2.2
        simp [slotWord]
        omega)
    simp only [Function.comp_apply, List.length_cons]
    have hh := Nat.mul_le_mul_right (2*B+1) (hdeg t ht)
    omega
  have hblocks : ((format d k p).map (fun t => t.2.length)).sum ≤ p.length * (1+3*D) := by
    simp only [format, List.map_map]
    apply sum_bound
    intro t ht
    have h := flatMap_length_bound t.2 (slotFormat d k) 3 (by intro i _; rfl)
    simp only [Function.comp_apply, List.length_cons]
    have hh := Nat.mul_le_mul_right 3 (hdeg t ht)
    omega
  have hterms : (format d k p).length = p.length := by simp [format]
  calc
    _ ≤ _ := hlen
    _ ≤ 7 * (p.length * (1+D*(2*B+1))) + 3 * (p.length * (1+3*D)) + p.length + 1 := by
      rw [hterms]
      gcongr
    _ = _ := by ring

omit [DecidableEq κ] in
theorem rendered_map {α : Type} (d k : ℕ) (v : Values κ) (f : α → κ) (p : SignedRow α) :
    rendered d k v (p.map fun t => (t.1,t.2.map f)) = rendered d k (v ∘ f) p := by
  simp [rendered, List.map_map, List.flatMap_map, Function.comp_def]

def emitMany (d k : ℕ) (loop scratch : κ) : List (SignedRow κ) → Command κ (Symbol d k)
  | [] => .skip
  | p :: ps => .seq (emit d k loop scratch p) (emitMany d k loop scratch ps)

/-- Print a constant-size catalogue of signed patterns in succession. -/
theorem exec_emitMany (d k : ℕ) {loop scratch : κ} (hls : loop ≠ scratch)
    (v : Values κ) (hl : v loop = 0) (hs : v scratch = 0)
    (ps : List (SignedRow κ)) (B T D : ℕ)
    (haddr : ∀ p ∈ ps, ∀ t ∈ p, ∀ i ∈ t.2, i ≠ loop ∧ i ≠ scratch ∧ v i ≤ B)
    (hsize : ∀ p ∈ ps, p.length ≤ T ∧ ∀ t ∈ p, t.2.length ≤ D) :
    ∃ xs, Exec (emitMany d k loop scratch ps) v xs v ∧
      xs.filter Op.active = rowCodes (ps.map (rendered d k v)) ∧
      xs.length ≤ ps.length * (T * (7*(1+D*(2*B+1)) + 3*(1+3*D) + 1)+1) := by
  induction ps with
  | nil => exact ⟨[], Exec.skip _, rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨xs, hx, hxf, hxl⟩ := exec_emit d k hls v hl hs p B D (haddr p (by simp))
      (hsize p (by simp)).2
    obtain ⟨ys, hy, hyf, hyl⟩ := ih (fun p hp => haddr p (by simp [hp]))
      (fun p hp => hsize p (by simp [hp]))
    refine ⟨xs ++ ys, hx.seq hy, ?_, ?_⟩
    · simp [rowCodes, hxf, hyf]
    · have hp := Nat.mul_le_mul_right (7*(1+D*(2*B+1)) + 3*(1+3*D) + 1) (hsize p (by simp)).1
      have hxb : xs.length ≤ T * (7*(1+D*(2*B+1)) + 3*(1+3*D) + 1)+1 := by omega
      rw [List.length_append, List.length_cons, Nat.add_mul, one_mul]
      exact (Nat.add_le_add hxb hyl).trans_eq (Nat.add_comm _ _)


end Networks.MatrixCompile.SeedRow

#print axioms Networks.MatrixCompile.SeedRow.exec_emit
