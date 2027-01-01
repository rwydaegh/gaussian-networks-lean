import Networks.MatrixCompileRange
import Networks.MatrixRenderSyntax

/-! The two inverse rows and the slot-cover and slot-commutation rows of
the matrix packing, printed by a fixed counter program. -/

namespace Networks.MatrixCompile.Packing

open Networks.MatrixProgram (Op termScript)
open Networks.MatrixPrinted (Symbol)
open Networks.MatrixRender (mono oneRow atom sub slotWord coverWord)
open Command

variable {κ : Type} [DecidableEq κ]

inductive Register where
  | slots | remaining | index | power | scratch
  deriving DecidableEq

instance : Fintype Register where
  elems := {.slots, .remaining, .index, .power, .scratch}
  complete x := by cases x <;> simp

variable (R : Register ↪ κ)

omit [DecidableEq κ] in
private theorem reg_ne {r s : Register} (h : r ≠ s) : R r ≠ R s :=
  fun he => h (R.injective he)

def inverses (d k : ℕ) : List (SignedRow (Symbol d k)) :=
  [sub (mono [.Ua, .U]) oneRow, sub (mono [.Ja, .J]) oneRow]

def coverage (d k L : ℕ) : SignedRow (Symbol d k) :=
  (false,[]) :: (List.range L).map fun i => (true, coverWord i)

def commutation (d k i : ℕ) : SignedRow (Symbol d k) :=
  MatrixRender.comm (atom .E) (mono (slotWord i))

def rows (d k L : ℕ) : List (SignedRow (Symbol d k)) :=
  inverses d k ++ [coverage d k L] ++ (List.range L).map (commutation d k)

private def coverFormat (d k : ℕ) (i : κ) : RowFormat κ (Symbol d k) :=
  [(true, [(.Ja,.counter i), (.E,.literal 1), (.J,.counter i)])]

private def slotFormat (d k : ℕ) (i : κ) : WordFormat κ (Symbol d k) :=
  [(.J,.counter i), (.D,.literal 1), (.Ja,.counter i)]

private def commFormat (d k : ℕ) (i : κ) : RowFormat κ (Symbol d k) :=
  [(false, slotFormat d k i ++ [(.E,.literal 1)]),
    (true, (.E,.literal 1) :: slotFormat d k i)]

private def coverProgram (d k : ℕ) : Command κ (Symbol d k) :=
  .seq (.emit (.term false))
    (.seq
      (forIndices (R .slots) (R .remaining) (R .index) (R .scratch)
        (emitTerms (R .power) (R .scratch) (coverFormat d k (R .index))))
      (.emit .clear))

private def commuteProgram (d k : ℕ) : Command κ (Symbol d k) :=
  forIndices (R .slots) (R .remaining) (R .index) (R .scratch)
    (emitRow (R .power) (R .scratch) (commFormat d k (R .index)))

def program (d k : ℕ) : Command κ (Symbol d k) :=
  .seq (emitList (rowCodes (inverses d k))) (.seq (coverProgram R d k) (commuteProgram R d k))

abbrev Ready (v : Values κ) : Prop :=
  ∀ r : Register, r ≠ .slots → v (R r) = 0

private theorem exec_cover (d k : ℕ) (v : Values κ) (hv : Ready R v) :
    ∃ xs, Exec (coverProgram R d k) v xs v ∧
      xs.filter Op.active = rowCode (coverage d k (v (R .slots))) ∧
      xs.length ≤ v (R .slots) * (14*v (R .slots)+25)+6 := by
  let L := v (R .slots)
  have he := exec_forIndices (ι := Symbol d k)
    (reg_ne R (by decide : Register.slots ≠ .remaining))
    (reg_ne R (by decide : Register.slots ≠ .scratch))
    (reg_ne R (by decide : Register.remaining ≠ .scratch))
    (reg_ne R (by decide : Register.index ≠ .remaining))
    (emitTerms (R .power) (R .scratch) (coverFormat d k (R .index))) v
    (hv .remaining (by decide)) (hv .index (by decide)) (hv .scratch (by decide))
    (fun i => termScript (true, coverWord i)) (14*L+17)
  have hb : ∀ i < L, let w := setReg (setReg v (R .index) i) (R .remaining) (L-(i+1))
      ∃ xs, Exec (emitTerms (R .power) (R .scratch) (coverFormat d k (R .index))) w xs w ∧
        xs.filter Op.active = termScript (true, coverWord i) ∧ xs.length ≤ 14*L+17 := by
    intro i hi w
    have hpower : w (R .power) = 0 := by
      simp [w, reg_ne R (by decide : Register.power ≠ .remaining),
        reg_ne R (by decide : Register.power ≠ .index), hv .power (by decide)]
    have hscratch : w (R .scratch) = 0 := by
      simp [w, reg_ne R (by decide : Register.scratch ≠ .remaining),
        reg_ne R (by decide : Register.scratch ≠ .index), hv .scratch (by decide)]
    have hindex : w (R .index) = i := by
      simp [w, reg_ne R (by decide : Register.index ≠ .remaining)]
    have ha : ∀ f ∈ coverFormat d k (R .index),
        ∀ p ∈ f.2, p.2.available (R .power) (R .scratch) := by
      intro f hf p hp
      simp only [coverFormat, List.mem_singleton] at hf
      subst f
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp [Exponent.available, reg_ne R (by decide : Register.index ≠ .power),
          reg_ne R (by decide : Register.index ≠ .scratch)]
    obtain ⟨xs, hx, ht, hlen⟩ :=
      exec_emitTerms (reg_ne R (by decide)) w hpower hscratch (coverFormat d k (R .index)) ha
    have hrow : renderRow w (coverFormat d k (R .index)) = [(true,coverWord i)] := by
      simp [coverFormat, renderRow, renderWord, Exponent.value, hindex, coverWord]
    rw [hrow] at ht hlen
    refine ⟨xs, hx, by simpa using ht, ?_⟩
    simp [MatrixPrintWords.letters, coverWord, coverFormat] at hlen
    omega
  obtain ⟨xs, hx, hxs, hlen⟩ := he hb
  refine ⟨[Op.term false] ++ (xs ++ [Op.clear]), ?_, ?_, ?_⟩
  · unfold coverProgram
    exact (Exec.emit (.term false) v).seq (hx.seq (Exec.emit .clear v))
  · simp [coverage, rowCode, termScript, List.flatMap_map, List.filter_cons, Op.active, hxs]
  · simp only [List.length_append, List.length_cons, List.length_nil]
    have hbudget : xs.length ≤ L*(14*L+25)+4 := hlen
    change 1 + (xs.length + 1) ≤ L*(14*L+25)+6
    omega

private theorem exec_commute (d k : ℕ) (v : Values κ) (hv : Ready R v) :
    ∃ xs, Exec (commuteProgram R d k) v xs v ∧
      xs.filter Op.active = rowCodes ((List.range (v (R .slots))).map (commutation d k)) ∧
      xs.length ≤ v (R .slots) * (28*v (R .slots)+63)+4 := by
  let L := v (R .slots)
  have he := exec_forIndices (ι := Symbol d k)
    (reg_ne R (by decide : Register.slots ≠ .remaining))
    (reg_ne R (by decide : Register.slots ≠ .scratch))
    (reg_ne R (by decide : Register.remaining ≠ .scratch))
    (reg_ne R (by decide : Register.index ≠ .remaining))
    (emitRow (R .power) (R .scratch) (commFormat d k (R .index))) v
    (hv .remaining (by decide)) (hv .index (by decide)) (hv .scratch (by decide))
    (fun i => rowCode (commutation d k i)) (28*L+55)
  have hb : ∀ i < L, let w := setReg (setReg v (R .index) i) (R .remaining) (L-(i+1))
      ∃ xs, Exec (emitRow (R .power) (R .scratch) (commFormat d k (R .index))) w xs w ∧
        xs.filter Op.active = rowCode (commutation d k i) ∧ xs.length ≤ 28*L+55 := by
    intro i hi w
    have hpower : w (R .power) = 0 := by
      simp [w, reg_ne R (by decide : Register.power ≠ .remaining),
        reg_ne R (by decide : Register.power ≠ .index), hv .power (by decide)]
    have hscratch : w (R .scratch) = 0 := by
      simp [w, reg_ne R (by decide : Register.scratch ≠ .remaining),
        reg_ne R (by decide : Register.scratch ≠ .index), hv .scratch (by decide)]
    have hindex : w (R .index) = i := by
      simp [w, reg_ne R (by decide : Register.index ≠ .remaining)]
    have ha : ∀ f ∈ commFormat d k (R .index),
        ∀ p ∈ f.2, p.2.available (R .power) (R .scratch) := by
      intro f hf p hp
      simp only [commFormat, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl <;>
        simp only [slotFormat, List.cons_append, List.nil_append, List.mem_cons,
          List.mem_nil_iff, or_false] at hp
      all_goals
        rcases hp with rfl | rfl | rfl | rfl <;>
          simp [Exponent.available, reg_ne R (by decide : Register.index ≠ .power),
            reg_ne R (by decide : Register.index ≠ .scratch)]
    obtain ⟨xs, hx, ht, hlen⟩ :=
      exec_emitRow (reg_ne R (by decide)) w hpower hscratch (commFormat d k (R .index)) ha
    have hrow : renderRow w (commFormat d k (R .index)) = commutation d k i := by
      simp [commFormat, slotFormat, renderRow, renderWord, Exponent.value, hindex, commutation,
        MatrixRender.comm, atom, mono, MatrixRender.mul, sub, MatrixRender.neg, slotWord, List.append_assoc]
    rw [hrow] at ht hlen
    refine ⟨xs, hx, ht, ?_⟩
    simp [MatrixPrintWords.letters, commutation, MatrixRender.comm, sub, MatrixRender.mul, MatrixRender.neg,
      atom, mono, slotWord, commFormat, slotFormat] at hlen
    omega
  obtain ⟨xs, hx, hxs, hlen⟩ := he hb
  exact ⟨xs, hx, by simpa [rowCodes, List.flatMap_map] using hxs, hlen⟩

/-- This counter program prints the packing equations at a given slot count
and leaves all registers available to any subsequent program. -/
theorem exec_program (d k : ℕ) (v : Values κ) (hv : Ready R v) :
    ∃ xs, Exec (program R d k) v xs v ∧
      xs.filter Op.active = rowCodes (rows d k (v (R .slots))) ∧
      xs.length ≤ 128*(v (R .slots)+1)^2 := by
  obtain ⟨a, ha, haf, hal⟩ := exec_cover R d k v hv
  obtain ⟨b, hb, hbf, hbl⟩ := exec_commute R d k v hv
  refine ⟨rowCodes (inverses d k) ++ (a ++ b),
    (exec_emitList _ _).seq (ha.seq hb), ?_, ?_⟩
  · have hinv : (rowCodes (inverses d k)).filter Op.active = rowCodes (inverses d k) := by
      rfl
    simp only [List.filter_append, hinv, haf, hbf]
    simp [rowCodes, rows, List.append_assoc]
  · have hinv : (rowCodes (inverses d k)).length = 10 := rfl
    rw [List.length_append, List.length_append, hinv]
    have h := add_le_add hal hbl
    have hpos : 0 ≤ v (R .slots) := Nat.zero_le _
    nlinarith

end Networks.MatrixCompile.Packing

#print axioms Networks.MatrixCompile.Packing.exec_program
