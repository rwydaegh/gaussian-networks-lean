import Networks.MatrixTapePacked
import Networks.MatrixRender
import Networks.MatrixTape

/-! Exact rendered rows and the exact clock realizing their execution. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Matrix Networks.MatrixClock Networks.MatrixSeed Networks.MatrixPrinted Networks.MatrixPrintWords
open scoped Matrix

variable {a d k n B : ℕ} [NeZero B]
variable {s : ListOfRows (d * (k * (n + 1)))}

theorem packed_typed (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) : MatrixRender.Typed (packedLetters h x P) := by
  intro l
  cases ht : Symbol.types l with
  | projection => exact packedLetters_proj h x P l ht
  | unitary => exact packedLetters_unitary h x P l ht
  | contraction => exfalso; cases l <;> cases ht

/-- All signed rows in the printer's fixed language hold exactly. -/
theorem packed_rendered_rows (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) :
    ∀ row ∈ MatrixRender.rows s, eval (packedLetters h x P) row = 0 :=
  MatrixRender.complete s _ (packed_typed h x P) rfl rfl (packed_level h x P)

variable {T : ℕ} {Q κ : Type}

theorem packed_solves {p : Control Q (Symbol d k) κ} (w : Path p n T)
    (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool) (P : PackedSeed s (prefixBits h x) a)
    (hclear : ∀ t < T - 1, w.script t = .clear →
      ∃ row ∈ MatrixRender.rows s, Emits w.script t row) : Solves w (packedLetters h x P) := by
  apply solves_of_emits
  intro t ht hc
  obtain ⟨row, hr, he⟩ := hclear t ht hc
  exact ⟨row, he, packed_rendered_rows h x P row hr⟩

/-- The packed letters and an admissible printer path give an exact model
of the stationary rational clock equations. -/
theorem packed_tape_exact [NeZero T] {f : Fixed Q (Symbol d k) κ}
    {w : Path (f.control T) n T} (hw : Admissible w)
    (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool) (P : PackedSeed s (prefixBits h x) a)
    (hclear : ∀ t < T - 1, w.script t = .clear →
      ∃ row ∈ MatrixRender.rows s, Emits w.script t row) :
    let m := localOfPath w (packedLetters h x P)
    Fixed.Valid m ∧ ∀ j, (f.residual j).eval (Fixed.assignment m T) = 0 :=
  exact_residuals hw _ (packedLetters_contract h x P) (packed_solves w h x P hclear)

/-- Perfection on the selected bit prefix gives a positive workspace, with
any positive repetition factor, and an exact model of the printer. -/
theorem perfect_tape_exact [NeZero T] {f : Fixed Q (Symbol d k) κ}
    {w : Path (f.control T) n T} (hw : Admissible w)
    (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool) (hp : s.Perfect (prefixBits h x))
    {r : ℕ} (hr : 0 < r)
    (hclear : ∀ t < T - 1, w.script t = .clear →
      ∃ row ∈ MatrixRender.rows s, Emits w.script t row) :
    ∃ b, 0 < s.L * (b*r) ∧ ∃ P : PackedSeed s (prefixBits h x) (s.L * (b*r)),
      let m := localOfPath w (packedLetters h x P)
      Fixed.Valid m ∧ ∀ j, (f.residual j).eval (Fixed.assignment m T) = 0 := by
  obtain ⟨b, hb, ⟨P⟩⟩ := pack_seed_perfect s _ hp r
  exact ⟨b, Nat.mul_pos s.pos (Nat.mul_pos hb hr), P, packed_tape_exact hw h x P hclear⟩

end Networks.MatrixProgram.Tape

#print axioms Networks.MatrixProgram.Tape.packed_tape_exact
#print axioms Networks.MatrixProgram.Tape.perfect_tape_exact
