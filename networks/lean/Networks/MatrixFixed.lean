import Networks.MatrixSyntax
import Networks.MatrixControllerTrace

/-! A fixed finite rational list controls every signed polynomial emitted
by an admissible path, with one constant independent of the level. -/

noncomputable section
namespace Networks.MatrixProgram.Fixed

open Networks.MatrixClock Networks.MatrixPrintWords
open scoped Matrix Matrix.Norms.Frobenius
variable {N T n : ℕ} {Q ι κ : Type}
variable [Fintype Q] [Fintype ι] [Fintype κ]

/-- Unnormalized root sum of squared residuals. The only parameter in the
assignment is the scalar clock increment I/T. -/
def error (p : Fixed Q ι κ) (m : Local N Q ι κ) (T : ℕ) : ℝ :=
  Real.sqrt (∑ j, ‖(p.residual j).eval (assignment m T)‖ ^ 2)

theorem rows_of_error (p : Fixed Q ι κ) (m : Local N Q ι κ) (T : ℕ) (hm : Valid m) :
    m.OutputRows (p.control T) T (p.error m T) := by
  apply rows_of_eval (Real.sqrt_nonneg _) hm
  intro j
  rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (f := fun i => ‖(p.residual i).eval (assignment m T)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- The selected scalar path determines the instructions. No matrix input
can select different output rows to avoid testing a polynomial. -/
def level (p : Fixed Q ι κ) (m : Local N Q ι κ) (hm : Valid m)
    (w : Path (p.control T) n T) : Level N n T ι κ (p.error m T) :=
  let h := p.rows_of_error m T hm
  Local.toLevel h w (Local.trace_rows h.toRows w)
    (fun _ ht => Local.gate_shift h.toRows w ht)

/-- One finite rational list charges a polynomial factor in clock time
for every tested sum of signed words, including arbitrary idle time. -/
theorem printed_row (p : Fixed Q ι κ) (m : Local N Q ι κ) (hm : Valid m)
    (w : Path (p.control T) n T) {t : ℕ} (ht : t < T - 1)
    {terms : List (Bool × List ι)} (h : Emits w.script t terms) :
    ‖eval m.X terms‖ ≤ 818 * (T : ℝ)^7 * p.error m T :=
  (p.level m hm w).row_error ht h

/-- With the local error budget and time scaling of the dyadic clocks, the
exponential base is 256. All matrices share the level's Frobenius divisor. -/
theorem printed_row_dyadic (p : Fixed Q ι κ) (m : Local N Q ι κ) (hm : Valid m)
    (w : Path (p.control T) n T) {t : ℕ} (ht : t < T - 1)
    {terms : List (Bool × List ι)} (h : Emits w.script t terms)
    {L A δ : ℝ} (hT : (T : ℝ) = L * 2^n) (he : p.error m T ≤ A * 2^n * δ) :
    ‖eval m.X terms‖ ≤ (818 * L^7 * A) * 256^n * δ :=
  (p.level m hm w).row_error_dyadic ht h hT he

theorem printed_row_exact (p : Fixed Q ι κ) (m : Local N Q ι κ) (hm : Valid m)
    (w : Path (p.control T) n T) {t : ℕ} (ht : t < T - 1)
    {terms : List (Bool × List ι)} (h : Emits w.script t terms)
    (hex : ∀ j, (p.residual j).eval (assignment m T) = 0) : eval m.X terms = 0 := by
  have he : p.error m T = 0 := by simp [error, hex]
  have hb := p.printed_row m hm w ht h
  rw [he, mul_zero] at hb
  exact norm_le_zero_iff.mp hb

end Networks.MatrixProgram.Fixed

#print axioms Networks.MatrixProgram.Fixed.printed_row
#print axioms Networks.MatrixProgram.Fixed.printed_row_dyadic
#print axioms Networks.MatrixProgram.Fixed.printed_row_exact

