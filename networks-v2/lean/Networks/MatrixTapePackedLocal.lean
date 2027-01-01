import Networks.MatrixTapePackedFactors
import Networks.MatrixTapePackedRender
import Networks.MatrixAssemblyGlobal

/-! Exact local data in the spatial workspace and common bit coordinates. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Matrix Networks.MatrixClock Networks.MatrixPrinted Networks.MatrixSeed
open Networks.MatrixAssembly
open scoped Matrix

variable {Q κ : Type} {d k B a n L : ℕ} [NeZero B]

/-- Exact cutoff-level data. The common bit syndromes act only on the shared
basis, while the seed and computation fit inside the level workspace. -/
structure LocalLevel (p : Fixed Q (Symbol d k) κ) (L : ℕ)
    (x : Fin B → Fin d × Fin k → Bool) (n : ℕ) (hB : n+1 ≤ B) (size : ℕ) where
  raw : Fixed.Var Q (Symbol d k) κ →
    Matrix (Fin size × BitBasis d k B) (Fin size × BitBasis d k B) ℝ
  kind : ∀ v, Global.KindValid (MatrixGlobal.rawKind Symbol.types (.local v)) (raw v)
  controllerUnitary : (raw .U)ᵀ * raw .U = 1
  letterUnitary : ∀ l, Symbol.types l = .unitary → (raw (.X l))ᵀ * raw (.X l) = 1
  residual : ∀ j, MatrixAssembly.eval
    (Global.localValue (fun _ : Unit => raw) L (fun _ => dyadic n) ()) (p.residual j) = 0
  pinB : ∀ j r, raw (.X (.B j r)) = tensorRight (Fin size) (BitBasis d k B) (bitB x j r)
  pinC : ∀ j r, raw (.X (.C j r)) = tensorRight (Fin size) (BitBasis d k B) (bitC j r)
  pinU : raw (.X .U) = tensorRight (Fin size) (BitBasis d k B) (bitU d k B)
  digit : ∀ j r, raw (.X (.T j r)) = if x (Fin.castLE hB (Fin.last n)) (j,r) then 1 else 0

private theorem reindex_transpose' {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (X : Matrix α α ℝ) :
    (reindexStarAlgEquiv ℝ ℝ e X)ᵀ = reindexStarAlgEquiv ℝ ℝ e Xᵀ := rfl

private theorem reindex_psd' {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {X : Matrix α α ℝ}
    (hX : X.PosSemidef) : (reindexStarAlgEquiv ℝ ℝ e X).PosSemidef :=
  hX.submatrix e.symm

private theorem reindex_kind {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {kind : Dove.Kind} {X : Matrix α α ℝ}
    (hX : Global.KindValid kind X) : Global.KindValid kind (reindexStarAlgEquiv ℝ ℝ e X) := by
  cases kind with
  | proj =>
    exact ⟨by rw [reindex_transpose', hX.1], by rw [← map_mul, hX.2]⟩
  | contr =>
    change (1 - (reindexStarAlgEquiv ℝ ℝ e X)ᵀ * reindexStarAlgEquiv ℝ ℝ e X).PosSemidef
    rw [reindex_transpose', ← map_mul, ← map_one (reindexStarAlgEquiv ℝ ℝ e), ← map_sub]
    exact reindex_psd' e hX
  | symm =>
    refine ⟨by rw [reindex_transpose', hX.1], ?_⟩
    rw [reindex_transpose', ← map_mul, ← map_one (reindexStarAlgEquiv ℝ ℝ e), ← map_sub]
    exact reindex_psd' e hX.2

private theorem gram_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {X : Matrix α α ℝ} (h : Xᵀ * X = 1) :
    (reindexStarAlgEquiv ℝ ℝ e X)ᵀ * reindexStarAlgEquiv ℝ ℝ e X = 1 := by
  rw [reindex_transpose', ← map_mul, h, map_one]

private theorem global_increment (L n : ℕ) : (L : ℝ)⁻¹ * dyadic n = MatrixMachine.History.increment (L*2^n) := by
  simp [MatrixMachine.History.increment, dyadic, Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv,
    _root_.mul_inv_rev, inv_pow, mul_comm]

private theorem raw_kind_fin {s : ListOfRows (d * (k * (n + 1)))} {p : Fixed Q (Symbol d k) κ}
    {T : ℕ} [NeZero T] {w : Path (p.control T) n T} (hw : Admissible w)
    (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool) (P : PackedSeed s (prefixBits h x) a)
    (v : Fixed.Var Q (Symbol d k) κ) :
    Global.KindValid (MatrixGlobal.rawKind Symbol.types (.local v)) (rootAssignment w (packedLetters h x P) v) := by
  have hh := rootAssignment_contract hw _ (packedLetters_contract h x P) v
  have hv := valid w _ (packedLetters_contract h x P)
  have hc := (Dove.isContraction_iff_norm_le_one _).mpr hh
  cases v with
  | H => exact hv.flag_project
  | P q => exact hv.state_project q
  | F i => exact hv.zero_project i
  | X l =>
    by_cases hkind : Symbol.types l = .projection
    · simpa only [MatrixGlobal.rawKind, hkind, ite_true, Global.KindValid, rootAssignment,
        Fixed.assignment, localOfPath] using
        lift_projection (T := T) (packedLetters_proj h x P l hkind)
    · simpa only [MatrixGlobal.rawKind, hkind, ite_false, Global.KindValid, Dove.IsContraction] using hc
  | _ => exact hc

private theorem materialize_reindex {q : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (e : Fin q ≃ α) (R : Fixed.Var Q (Symbol d k) κ → Mat q)
    (hi : R .inc = MatrixMachine.History.increment (L*2^n) • 1)
    (v : Fixed.Var Q (Symbol d k) κ) :
    Global.localValue (fun _ : Unit => fun v => reindexStarAlgEquiv ℝ ℝ e (R v)) L
        (fun _ => dyadic n) () v =
      reindexStarAlgEquiv ℝ ℝ e (materialize R v) := by
  cases v with
  | inc =>
    simp only [Global.localValue, materialize, hi, map_smul, map_one, smul_smul, global_increment]
  | K | C _ | B _ => simp only [Global.localValue, materialize, reindex_transpose', map_mul]
  | _ => rfl

set_option maxHeartbeats 1500000 in
/-- Put a single exact local computation in the spatial coordinates used by
the global assembly. The clock moves only inside its own level. -/
def localLevelOfPacked [NeZero (L*2^n)] {s : ListOfRows (d * (k * (n + 1)))}
    {p : Fixed Q (Symbol d k) κ} {w : Path (p.control (L*2^n)) n (L*2^n)}
    (hw : Admissible w) (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a)
    (hclear : ∀ t < L*2^n-1, w.script t = .clear →
      ∃ row ∈ MatrixRender.rows s, Emits w.script t row) :
    LocalLevel p L x n h (a * (L*2^n)) := by
  let T := L*2^n
  let Ω := BitBasis d k B
  let A := packedLetters h x P
  let R := rootAssignment w A
  let e := tensorClockIndex a T Ω
  let F := (reindexStarAlgEquiv ℝ ℝ e).toStarAlgHom
  have hex := packed_tape_exact hw h x P hclear
  have hrX (v : Symbol d k) : R (.X v) = lift (a * Fintype.card Ω) T (A v) := rfl
  refine {
    raw := fun v => F (R v)
    kind := fun v => reindex_kind e (raw_kind_fin hw h x P v)
    controllerUnitary := gram_reindex e hex.1.unitary
    letterUnitary := fun v hv => gram_reindex e (lift_unitary (T := T) (packedLetters_unitary h x P v hv))
    residual := ?_, pinB := ?_, pinC := ?_, pinU := ?_, digit := ?_ }
  · intro j
    have hmat (v : Fixed.Var Q (Symbol d k) κ) :
        Global.localValue (fun _ : Unit => fun v => F (R v)) L (fun _ => dyadic n) () v =
          F (Fixed.assignment (localOfPath w A) T v) :=
      (materialize_reindex (L := L) (n := n) e R rfl v).trans
        (congrArg F (rootAssignment_correct hw A v))
    rw [funext hmat, MatrixAssembly.eval_map, MatrixAssembly.eval_fin, hex.2 j, map_zero]
  · intro j r
    change reindexRingEquiv ℝ e (R (.X (.B j r))) = _
    rw [hrX]
    exact packed_clock_B (T := T) h x P j r
  · intro j r
    change reindexRingEquiv ℝ e (R (.X (.C j r))) = _
    rw [hrX]
    exact packed_clock_C (T := T) h x P j r
  · change reindexRingEquiv ℝ e (R (.X .U)) = _
    rw [hrX]
    exact packed_clock_U (T := T) h x P
  · intro j r
    change F (R (.X (.T j r))) = _
    rw [hrX]
    change F (lift _ T (if x (Fin.castLE h (Fin.last n)) (j,r) then 1 else 0)) = _
    cases x (Fin.castLE h (Fin.last n)) (j,r) <;> simp

end Networks.MatrixProgram.Tape

#print axioms Networks.MatrixProgram.Tape.localLevelOfPacked
