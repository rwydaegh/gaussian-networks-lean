import Networks.MatrixTapeAlgebra

/-! Store an admissible scalar execution trace around the cyclic clock. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Networks.MatrixClock Networks.MatrixMachine.History Networks.MatrixPrintWords
open scoped Matrix Fin.NatCast Classical

variable {d n T : ℕ} {Q ι κ : Type} {p : Control Q ι κ}

/-- The extra conditions needed to realize a path with exact stationary
rows. Every counter has a flag, even on ticks that test another counter.
When a state has no test, the two stationary gates are the same. -/
structure Admissible (w : Path p n T) : Prop where
  bounds : ∀ i t, t < T → 0 ≤ w.value i t ∧ w.value i t ≤ 1
  gap : ∀ i t, t < T → w.value i t = 0 ∨ increment T ≤ w.value i t
  untested : ∀ q, p.test q = none →
    p.next q true = p.next q false ∧ p.output q true = p.output q false ∧
    p.slope q true = p.slope q false ∧ p.offset q true = p.offset q false

/-- Each clear instruction tests a zero partial sum on the given letters. -/
def Solves (w : Path p n T) (X : ι → Mat d) : Prop :=
  ∀ t < T - 1, w.script t = .clear → (ideal T X w.script t).2 = 0

theorem solves_of_emits (w : Path p n T) (X : ι → Mat d)
    (h : ∀ t < T - 1, w.script t = .clear →
      ∃ terms, Emits w.script t terms ∧ eval X terms = 0) : Solves w X := by
  have hpos : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) w.length
  have hT : 0 < T := by exact_mod_cast hpos
  intro t ht hc
  obtain ⟨terms, hem, hzero⟩ := h t ht hc
  have hs := hem.correct hT X
  rw [hzero] at hs
  exact (smul_eq_zero.mp hs.symm).resolve_left hpos.ne'

/-- The block of a projection for a condition is either zero or identity. -/
def mark (d : ℕ) (b : Prop) : Mat d := if b then 1 else 0

theorem mark_projection (d : ℕ) (b : Prop) : Capacity.Edge.IsProjection (mark d b) := by
  by_cases hb : b <;> simp [mark, hb, Capacity.Edge.IsProjection]

def clockBlocks (d T : ℕ) (s : Fin T) : Mat d := ((s.val : ℝ) * increment T) • (1 : Mat d)

def flagBlocks (d T : ℕ) (s : Fin T) : Mat d := mark d (s.val = T - 1)

def stateBlocks (d : ℕ) (w : Path p n T) (q : Q) (s : Fin T) : Mat d := mark d (w.state s.val = q)

def counterBlocks (d : ℕ) (w : Path p n T) (i : κ) (s : Fin T) : Mat d :=
  w.value i s.val • (1 : Mat d)

def zeroBlocks (d : ℕ) (w : Path p n T) (i : κ) (s : Fin T) : Mat d := mark d (w.value i s.val = 0)

def slackBlocks (d : ℕ) (w : Path p n T) (i : κ) (s : Fin T) : Mat d :=
  max 0 (w.value i s.val - increment T) • (1 : Mat d)

def wordBlocks (w : Path p n T) (X : ι → Mat d) (s : Fin T) : Mat d := (ideal T X w.script s.val).1

def sumBlocks (w : Path p n T) (X : ι → Mat d) (s : Fin T) : Mat d := (ideal T X w.script s.val).2

/-- Realize a path on `T` clock slots, each with a copy of the input letters.
Time zero is the first slot and the last slot is the reset flag. -/
def localOfPath [NeZero T] (w : Path p n T) (X : ι → Mat d) : Local (d * T) Q ι κ where
  U := clockShift d T
  K := store d T (clockBlocks d T)
  H := store d T (flagBlocks d T)
  P q := store d T (stateBlocks d w q)
  C i := store d T (counterBlocks d w i)
  F i := store d T (zeroBlocks d w i)
  B i := store d T (slackBlocks d w i)
  X l := lift d T (X l)
  Z := store d T (wordBlocks w X)
  Y := store d T (sumBlocks w X)

@[simp] theorem localOfPath_letter [NeZero T] (w : Path p n T) (X : ι → Mat d) (i : ι) :
    (localOfPath w X).X i = lift d T (X i) := rfl

section Contractions

open scoped Matrix.Norms.L2Operator

private theorem ideal_contract {X : ι → Mat d} (hX : ∀ i, Contraction (X i))
    (op : ℕ → Op ι) (hT : 0 < T) (t : ℕ) :
    Contraction (ideal T X op t).1 ∧ opNorm (ideal T X op t).2 ≤ (t : ℝ) * increment T := by
  have hinc : 0 ≤ increment T := by unfold increment; positivity
  induction t with
  | zero =>
    rw [ideal_zero]
    exact ⟨contraction_one, by simp [opNorm]⟩
  | succ t ih =>
    rw [ideal_succ]
    let P := ideal T X op t
    have hs : (t : ℝ) * increment T ≤ ((t + 1 : ℕ) : ℝ) * increment T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ t) hinc
    have hy := ih.2.trans hs
    cases ho : op t with
    | idle =>
      simpa [update, Op.restart, Op.factor, Op.keep, Op.addend, P] using And.intro ih.1 hy
    | letter l =>
      have hz := (hX l).mul ih.1
      simpa [update, Op.restart, Op.factor, Op.keep, Op.addend, P] using And.intro hz hy
    | clear =>
      simpa [update, Op.restart, Op.factor, Op.keep, Op.addend, opNorm] using
        And.intro (contraction_one (N := d)) (show (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * increment T by positivity)
    | term neg =>
      have hc : ‖P.1‖ ≤ 1 := ih.1
      have hb : ‖(Op.term neg : Op ι).addend T • P.1‖ ≤ increment T := by
        rw [norm_smul, Real.norm_eq_abs]
        simpa only [mul_one, increment] using mul_le_mul ((Op.term neg : Op ι).addend_le T) hc
          (norm_nonneg _) hinc
      have hyTerm : opNorm (P.2 + (Op.term neg : Op ι).addend T • P.1) ≤ ((t + 1 : ℕ) : ℝ) * increment T := by
        refine (norm_add_le _ _).trans ((add_le_add ih.2 hb).trans ?_)
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      simpa [update, Op.restart, Op.factor, Op.keep, P] using And.intro (contraction_one (N := d)) hyTerm

/-- The clock, finite state, zero flags and all stored contractions have the
required type conditions. The counter range is checked separately below. -/
theorem valid [NeZero T] (w : Path p n T) (X : ι → Mat d) (hX : ∀ i, Contraction (X i)) :
    Fixed.Valid (localOfPath w X) where
  unitary := clockShift_unitary _ _
  contract := clockShift_contract _ _
  counter := store_contract fun s => by
    have ht : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
    have hs : (s.val : ℝ) ≤ T := by exact_mod_cast s.isLt.le
    apply scalar_contract (by unfold increment; positivity)
    simpa [increment, div_eq_mul_inv] using (div_le_one₀ ht).mpr hs
  flag_project := store_projection fun s => mark_projection _ _
  state_project _ := store_projection fun s => mark_projection _ _
  zero_project _ := store_projection fun s => mark_projection _ _
  slack_pos _ := store_psd fun s => Matrix.PosSemidef.one.smul (le_max_left _ _)
  letter i := lift_contract (hX i)
  zc := store_contract fun s => (ideal_contract hX w.script (Nat.pos_of_ne_zero (NeZero.ne T)) s.val).1
  yc := store_contract fun s => by
    have ht : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
    have hs : (s.val : ℝ) ≤ T := by exact_mod_cast s.isLt.le
    apply (ideal_contract hX w.script (Nat.pos_of_ne_zero (NeZero.ne T)) s.val).2.trans
    simpa [increment, div_eq_mul_inv] using (div_le_one₀ ht).mpr hs

theorem counter_contraction [NeZero T] {w : Path p n T} (hw : Admissible w) (X : ι → Mat d) (i : κ) :
    Contraction ((localOfPath w X).C i) :=
  store_contract fun s => scalar_contract (hw.bounds i s.val s.isLt).1 (hw.bounds i s.val s.isLt).2

end Contractions

end Networks.MatrixProgram.Tape
