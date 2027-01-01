import Networks.MatrixTapeRows

/-! Positive counter registers can be supplied as exact squares of raw
contractions. This also records how unaffected letters lift to the tape. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Networks.MatrixClock Networks.MatrixMachine.History Networks.MatrixPrintWords
open Matrix
open scoped Matrix

variable {d n T : ℕ} {ι κ Q : Type} {p : Control Q ι κ}

@[simp] theorem lift_word (X : ι → Mat d) (ls : List ι) :
    word (fun i => lift d T (X i)) ls = lift d T (word X ls) := by
  induction ls with
  | nil => simp [word]
  | cons l ls ih => simp [word, ih]

@[simp] theorem lift_eval (X : ι → Mat d) (terms : List (Bool × List ι)) :
    eval (fun i => lift d T (X i)) terms = lift d T (eval X terms) := by
  induction terms with
  | nil => simp [eval]
  | cons head terms ih =>
    obtain ⟨neg, ls⟩ := head
    cases neg <;> simp [eval, signed, ih]

theorem lift_projection {X : Mat d} (h : Capacity.Edge.IsProjection X) :
    Capacity.Edge.IsProjection (lift d T X) := store_projection (fun _ => h)

theorem lift_unitary {X : Mat d} (h : Xᵀ * X = 1) :
    (lift d T X)ᵀ * lift d T X = 1 := by
  have he : (lift d T X)ᵀ = lift d T Xᵀ := store_transpose _
  rw [he, ← map_mul, h, map_one]

private def squareRootBlocks (d : ℕ) (a : Fin T → ℝ) : Mat (d * T) :=
  store d T (fun s => Real.sqrt (a s) • (1 : Mat d))

private theorem root_gram (a : Fin T → ℝ) (ha : ∀ s, 0 ≤ a s) :
    (squareRootBlocks d a)ᵀ * squareRootBlocks d a = store d T (fun s => a s • 1) := by
  rw [squareRootBlocks, store_transpose, store_mul]
  congr 1
  funext s
  rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
    ← pow_two, Real.sq_sqrt (ha s)]

private theorem root_contract (a : Fin T → ℝ) (ha : ∀ s, a s ≤ 1) :
    Contraction (squareRootBlocks d a) :=
  store_contract fun s => scalar_contract (Real.sqrt_nonneg _) ((Real.sqrt_le_one).2 (ha s))

private theorem cast_period_pos [NeZero T] : (0 : ℝ) < T := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)

/-- Use square roots for exactly the three positive registers designated
by the ambient polynomial syntax. -/
def rootAssignment [NeZero T] (w : Path p n T) (X : ι → Mat d) : Fixed.Var Q ι κ → Mat (d*T)
  | .K => squareRootBlocks d (fun s => (s.val : ℝ) * increment T)
  | .C i => squareRootBlocks d (fun s => w.value i s.val)
  | .B i => squareRootBlocks d (fun s => max 0 (w.value i s.val - increment T))
  | a => Fixed.assignment (localOfPath w X) T a

/-- Interpret the three positive registers as adjoint squares. -/
def materialize {A : ℕ} (x : Fixed.Var Q ι κ → Mat A) : Fixed.Var Q ι κ → Mat A
  | .K => (x .K)ᵀ * x .K
  | .C i => (x (.C i))ᵀ * x (.C i)
  | .B i => (x (.B i))ᵀ * x (.B i)
  | v => x v

/-- Materializing the raw positive-register letters gives the exact tape
assignment, without changing any other letter. -/
theorem rootAssignment_correct [NeZero T] {w : Path p n T} (hw : Admissible w)
    (X : ι → Mat d) (v : Fixed.Var Q ι κ) :
    materialize (rootAssignment w X) v = Fixed.assignment (localOfPath w X) T v := by
  cases v with
  | K =>
    apply root_gram
    intro s
    unfold increment
    positivity
  | C i => exact root_gram _ (fun s => (hw.bounds i s.val s.isLt).1)
  | B i => exact root_gram _ (fun s => le_max_left _ _)
  | _ => rfl

/-- Every variable of the raw cyclic tape is a contraction. -/
theorem rootAssignment_contract [NeZero T] {w : Path p n T} (hw : Admissible w)
    (X : ι → Mat d) (hX : ∀ i, Contraction (X i)) (v : Fixed.Var Q ι κ) :
    Contraction (rootAssignment w X v) := by
  have h := valid w X hX
  have ht := cast_period_pos (T := T)
  have hinc : 0 ≤ increment T := inv_nonneg.mpr ht.le
  cases v with
  | U => exact h.contract
  | K =>
    apply root_contract
    intro s
    have hs : (s.val : ℝ) ≤ T := by exact_mod_cast s.isLt.le
    change (s.val : ℝ) * (T : ℝ)⁻¹ ≤ 1
    rwa [← div_eq_mul_inv, div_le_one₀ ht]
  | H => exact contraction_projection h.flag_project
  | Z => exact h.zc
  | Y => exact h.yc
  | inc =>
    apply scalar_contract hinc
    have hT : (1 : ℝ) ≤ T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans w.length
    exact inv_le_one_of_one_le₀ hT
  | P q => exact contraction_projection (h.state_project q)
  | C i => exact root_contract _ (fun s => (hw.bounds i s.val s.isLt).2)
  | F i => exact contraction_projection (h.zero_project i)
  | B i =>
    apply root_contract
    intro s
    exact max_le zero_le_one ((sub_le_self _ hinc).trans (hw.bounds i s.val s.isLt).2)
  | X l => exact h.letter l

end Networks.MatrixProgram.Tape
