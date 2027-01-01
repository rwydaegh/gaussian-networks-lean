import Networks.MatrixTapePackedRender
import Networks.MatrixCompile

/-! Exact realization using the path of a semantic counter printer. -/
noncomputable section
namespace Networks.MatrixProgram.Tape
open Networks.MatrixSeed Networks.MatrixPrinted
variable {d k n B : ℕ} [NeZero B] {Q κ : Type}
variable {s : ListOfRows (d * (k * (n + 1)))}

/-- The compiler's bounds and branch identities supply admissibility. -/
theorem compiled_admissible [DecidableEq κ]
    (p : MatrixCompile.CounterProgram Q κ (Symbol d k)) {L : ℕ} (hL : 0 < L)
    (hfit : p.Fits n (MatrixCompile.period L n)) : Admissible (p.path hL n) where
  bounds i _ ht := p.path_value_mem hL n hfit i ht
  gap i t _ := p.path_value_gap hL n i t
  untested q hq := by
    obtain ⟨hn,ho,hs,hb⟩ := p.untested L (q := q) hq
    refine ⟨hn.symm, ho.symm, ?_, ?_⟩
    · funext i
      simpa only [Fixed.control] using congrArg (fun q : ℚ => (q : ℝ)) (hs i).symm
    · funext i
      simpa only [Fixed.control] using congrArg (Fixed.value _) (hb i).symm

/-- The initial counting ticks are idle. Each test on the compiled path
therefore comes from a test of a row emitted by the underlying program. -/
theorem compiled_clears [DecidableEq κ]
    (p : MatrixCompile.CounterProgram Q κ (Symbol d k)) {L : ℕ} (hL : 0 < L)
    (hclear : ∀ t, p.output n t = .clear →
      ∃ row ∈ MatrixRender.rows s, Emits (p.output n) t row) :
    ∀ t < MatrixCompile.period L n - 1, (p.path hL n).script t = .clear →
      ∃ row ∈ MatrixRender.rows s, Emits (p.path hL n).script t row := by
  intro t _ ht
  by_cases hn : t ≤ n
  · rw [p.path_script_init hL hn] at ht
    cases ht
  · let u := t - (n+1)
    have hu : t = n+1+u := by dsimp [u]; omega
    rw [hu, p.path_script_run hL] at ht
    obtain ⟨row, hr, he⟩ := hclear u ht
    rw [hu]
    exact ⟨row, hr, (p.path_emits_iff hL n u row).mpr he⟩

/-- A perfect seed and the semantic counter printer give an exact stationary
controller model on the cyclic tape. -/
theorem perfect_compiled_tape [DecidableEq κ]
    (p : MatrixCompile.CounterProgram Q κ (Symbol d k)) {L : ℕ} (hL : 0 < L)
    (hfit : p.Fits n (MatrixCompile.period L n))
    (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool) (hp : s.Perfect (prefixBits h x))
    {r : ℕ} (hr : 0 < r)
    (hclear : ∀ t, p.output n t = .clear →
      ∃ row ∈ MatrixRender.rows s, Emits (p.output n) t row) :
    let T := MatrixCompile.period L n
    letI : NeZero T := ⟨(show 0 < MatrixCompile.period L n by unfold MatrixCompile.period; positivity).ne'⟩
    ∃ b, 0 < s.L * (b*r) ∧ ∃ P : PackedSeed s (prefixBits h x) (s.L * (b*r)),
      let m := localOfPath (p.path hL n) (packedLetters h x P)
      Fixed.Valid m ∧ ∀ j, ((p.fixed L).residual j).eval (Fixed.assignment m T) = 0 := by
  dsimp only
  let _ : NeZero (MatrixCompile.period L n) := ⟨(show 0 < MatrixCompile.period L n by unfold MatrixCompile.period; positivity).ne'⟩
  exact perfect_tape_exact (compiled_admissible p hL hfit) h x hp hr (compiled_clears p hL hclear)

end Networks.MatrixProgram.Tape

#print axioms Networks.MatrixProgram.Tape.perfect_compiled_tape
