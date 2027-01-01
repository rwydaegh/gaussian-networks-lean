import Networks.MatrixGlobalClock

/-! Typed local coordinates and uniform controller compression. -/

noncomputable section

namespace Networks.MatrixGlobal

open Networks.MatrixClock Networks.MatrixProgram Matrix
open scoped Matrix Matrix.Norms.Frobenius

variable {N : ℕ} {Q ι κ : Type}

/-- The extra domain information needed by the corner controller. -/
inductive LocalKind where
  | projection | contraction | positive | unitary

def LocalKind.Valid (k : LocalKind) (A : Mat N) : Prop :=
  match k with
  | .projection => Capacity.Edge.IsProjection A
  | .contraction => Contraction A
  | .positive => A.PosSemidef ∧ Contraction A
  | .unitary => Aᵀ * A = 1

theorem LocalKind.Valid.contraction {k : LocalKind} {A : Mat N} (h : k.Valid A) :
    Contraction A := by
  cases k with
  | projection => exact contraction_projection h
  | contraction => exact h
  | positive => exact h.2
  | unitary => exact (contraction_iff_psd _).2 (by rw [show Aᵀ * A = 1 from h, sub_self]; exact PosSemidef.zero)

def LetterKind.localKind : LetterKind → LocalKind
  | .projection => .projection
  | .contraction => .contraction
  | .unitary => .unitary

def localKind (types : ι → LetterKind) : Fixed.Var Q ι κ → LocalKind
  | .U => .unitary
  | .H | .P _ | .F _ => .projection
  | .K | .C _ | .B _ => .positive
  | .X l => (types l).localKind
  | _ => .contraction

def asLocal (b : Fixed.Var Q ι κ → Mat N) : Local N Q ι κ where
  U := b .U
  K := b .K
  H := b .H
  P i := b (.P i)
  C i := b (.C i)
  F i := b (.F i)
  B i := b (.B i)
  X i := b (.X i)
  Z := b .Z
  Y := b .Y

theorem assignment_asLocal (b : Fixed.Var Q ι κ → Mat N) (T : ℕ)
    (h : b .inc = MatrixMachine.History.increment T • 1) : Fixed.assignment (asLocal b) T = b := by
  funext v
  cases v <;> try rfl
  exact h.symm

theorem valid_asLocal (types : ι → LetterKind) (b : Fixed.Var Q ι κ → Mat N)
    (h : ∀ v, (localKind types v).Valid (b v)) : Fixed.Valid (asLocal b) where
  unitary := h .U
  contract := (h .U).contraction
  counter := (h .K).contraction
  flag_project := h .H
  state_project q := h (.P q)
  zero_project i := h (.F i)
  slack_pos i := (h (.B i) : (b (.B i)).PosSemidef ∧ Contraction (b (.B i))).1
  letter i := (h (.X i)).contraction
  zc := h .Z
  yc := h .Y

private theorem raw_local_projection (types : ι → LetterKind) (period : ℕ)
    (x : Assignment N Q ι κ) (hx : ∀ v, (rawKind types v).Valid (x v))
    (v : Fixed.Var Q ι κ) (hv : localKind types v = .projection) :
    Capacity.Edge.IsProjection (localAssignment period x v) := by
  cases v with
  | H => exact hx (.local .H)
  | P q => exact hx (.local (.P q))
  | F i => exact hx (.local (.F i))
  | X l =>
    have ht : types l = .projection := by
      cases h : types l <;> simp [localKind, h, LetterKind.localKind] at hv ⊢
    have hh := hx (.local (.X l))
    simpa [rawKind, ht, Dove.Kind.Valid, localAssignment, localExpr, Dove.Expr.eval] using hh
  | _ => simp [localKind] at hv

private theorem raw_local_positive (types : ι → LetterKind) (period : ℕ)
    (x : Assignment N Q ι κ) (v : Fixed.Var Q ι κ) (hv : localKind types v = .positive) :
    (localAssignment period x v).PosSemidef := by
  cases v with
  | K =>
    rw [localAssignment_K, ← conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  | C i =>
    rw [localAssignment_C, ← conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  | B i =>
    rw [localAssignment_B, ← conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  | X l => cases h : types l <;> simp [localKind, h, LetterKind.localKind] at hv
  | _ => simp [localKind] at hv

variable [Fintype Q] [Fintype ι] [Fintype κ]

private theorem raw_local_unitary_error (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ)
    (x : Assignment N Q ι κ) (v : Fixed.Var Q ι κ) (hv : localKind types v = .unitary) :
    ‖(localAssignment period x v)ᵀ * localAssignment period x v - 1‖ ≤ error p types period x := by
  cases v with
  | U =>
    simpa only [residual, eval_exprSub, eval_exprSquare, Dove.Expr.eval, Rat.cast_one, one_smul,
      localAssignment, localExpr] using row_le_error p types period x .controllerUnitary
  | X l =>
    have ht : types l = .unitary := by
      cases h : types l <;> simp [localKind, h, LetterKind.localKind] at hv ⊢
    simpa [residual, ht, Dove.Expr.eval, localAssignment, localExpr] using
      row_le_error p types period x (.letterUnitary l)
  | _ => simp [localKind] at hv

/-- A common Frobenius budget for the controller at level `n`. -/
def levelError (δ : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ n * δ

theorem error_le_levelError {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : δ ≤ levelError δ n := by
  calc
    δ = 1 * δ := (one_mul δ).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hδ

private theorem localIncrement (period n : ℕ) :
    MatrixMachine.History.increment (period * 2 ^ n) = (period : ℝ)⁻¹ * dyadic n := by
  simp [MatrixMachine.History.increment, Nat.cast_mul, Nat.cast_pow, dyadic,
    inv_pow, one_div, mul_comm]

/-- The ambient locality rows control the commutators with each exact level. -/
theorem RoundedClock.local_comm (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ)
    (x : Assignment N Q ι κ) (L : RoundedClock x (error p types period x))
    (v : Fixed.Var Q ι κ) (hv : Contraction (localAssignment period x v)) (n : ℕ) :
    ‖L.levels.E n * localAssignment period x v - localAssignment period x v * L.levels.E n‖ ≤
      26 * levelError (error p types period x) n := by
  have h := row_le_error p types period x (.locality v)
  rw [eval_locality, eval_clock] at h
  have hr := L.round_error
  rw [eval_clock] at hr
  refine (L.levels.letter _ hv n).trans ?_
  calc
    _ ≤ (2 : ℝ) ^ (n + 1) * (13 * error p types period x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by unfold levelError; rw [pow_succ]; ring

private theorem increment_corner_error (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ)
    (hperiod : 0 < period) (x : Assignment N Q ι κ)
    (L : RoundedClock x (error p types period x)) (n : ℕ)
    (c : GraphCorner.Coordinates (L.levels.E n)) :
    ‖L.levels.E n * localAssignment period x .inc * L.levels.E n -
      c.extend (MatrixMachine.History.increment (period * 2 ^ n) • 1)‖ ≤ 6 * error p types period x := by
  let P := L.levels.E n
  let B := L.levels.B
  let A := clock.eval x
  let r := (period : ℝ)⁻¹
  have hP := L.levels.projection n
  have hPeigen : P * B * P = dyadic n • P := by
    rw [mul_assoc, show B * P = dyadic n • P from L.levels.eigen n, mul_smul_comm, hP.2]
  have hext (t : ℝ) : c.extend (t • 1) = t • P := by
    calc
      _ = t • c.extend 1 := by
        simp only [GraphCorner.Coordinates.extend, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [c.extend_one]
  have he : P * localAssignment period x .inc * P -
      c.extend (MatrixMachine.History.increment (period * 2 ^ n) • 1) =
        r • (P * (A - B) * P) := by
    rw [localAssignment_inc, localIncrement, hext, mul_smul_comm, smul_mul_assoc, ← smul_smul]
    change r • (P * A * P) - r • (dyadic n • P) = _
    rw [← hPeigen, mul_sub, sub_mul, smul_sub]
  change ‖P * localAssignment period x .inc * P - _‖ ≤ _
  rw [he, norm_smul, Real.norm_eq_abs]
  have hperiod' : (1 : ℝ) ≤ period := by exact_mod_cast hperiod
  have hr : |r| ≤ 1 := by
    rw [abs_of_nonneg (by dsimp [r]; positivity)]
    exact inv_le_one_of_one_le₀ hperiod'
  have hc := contraction_projection hP
  have hproj : ‖P * (A - B) * P‖ ≤ 6 * error p types period x :=
    ((mul_right_le hc _).trans (mul_left_le hc _)).trans L.round_error
  calc
    _ ≤ 1 * ‖P * (A - B) * P‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using hproj

set_option maxHeartbeats 850000 in
private theorem coordinate_choice (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ)
    (hperiod : 0 < period) (x : Assignment N Q ι κ) (hx : (system p types period).Valid x)
    (L : RoundedClock x (error p types period x)) (n : ℕ)
    (c : GraphCorner.Coordinates (L.levels.E n)) :
    ∃ b : Fixed.Var Q ι κ → Mat c.dim,
      (∀ v, (localKind types v).Valid (b v)) ∧
      b .inc = MatrixMachine.History.increment (period * 2 ^ n) • 1 ∧
      ∀ v, ‖L.levels.E n * localAssignment period x v * L.levels.E n - c.extend (b v)‖ ≤
        32 * levelError (error p types period x) n := by
  let P := L.levels.E n
  let A := localAssignment period x
  let δ := error p types period x
  let ε := levelError δ n
  let inc := MatrixMachine.History.increment (period * 2 ^ n) • (1 : Mat c.dim)
  have hδ : 0 ≤ δ := error_nonneg p types period x
  have hε : 0 ≤ ε := by dsimp [ε, levelError]; positivity
  have hεδ : δ ≤ ε := error_le_levelError hδ n
  have hall (v : Fixed.Var Q ι κ) := localAssignment_contraction types period hperiod x hx v
  have hallLoc (v : Fixed.Var Q ι κ) : ‖P * A v - A v * P‖ ≤ 26 * ε :=
    L.local_comm p types period x v (hall v) n
  have hchoices (v : Fixed.Var Q ι κ) : ∃ B : Mat c.dim, (localKind types v).Valid B ∧
      (v = .inc → B = inc) ∧ ‖P * A v * P - c.extend B‖ ≤ 32 * ε := by
    by_cases hinc : v = .inc
    · subst v
      refine ⟨inc, ?_, (fun _ => rfl), ?_⟩
      · change Contraction inc
        apply scaled_contraction contraction_one
        dsimp only [inc, MatrixMachine.History.increment]
        rw [abs_of_nonneg (by positivity)]
        apply inv_le_one_of_one_le₀
        exact_mod_cast (show 0 < period * 2 ^ n by positivity)
      · exact (increment_corner_error p types period hperiod x L n c).trans (by linarith)
    · cases hk : localKind types v with
      | projection =>
        obtain ⟨B, hB, hclose, _⟩ :=
          MatrixCompress.exists_rounded_projection c (A v) (raw_local_projection types period x hx v hk)
        refine ⟨B, hB, (fun h => (hinc h).elim), ?_⟩
        rw [norm_sub_rev]
        exact hclose.trans ((hallLoc v).trans (by linarith))
      | contraction =>
        refine ⟨c.compress (A v), MatrixCompress.contraction_compress c _ (hall v),
          (fun h => (hinc h).elim), ?_⟩
        rw [c.extend_compress, sub_self, norm_zero]
        positivity
      | positive =>
        refine ⟨c.compress (A v), ⟨c.compress_posSemidef (raw_local_positive types period x v hk),
          MatrixCompress.contraction_compress c _ (hall v)⟩, (fun h => (hinc h).elim), ?_⟩
        rw [c.extend_compress, sub_self, norm_zero]
        positivity
      | unitary =>
        obtain ⟨U, hU⟩ := MatrixCompress.exists_rounded_unitary_of_defect c (A v) (hall v)
        have hu : (U : Mat c.dim)ᵀ * (U : Mat c.dim) = 1 := by
          simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
            Unitary.coe_star_mul_self U
        refine ⟨U, hu, (fun h => (hinc h).elim), ?_⟩
        rw [norm_sub_rev]
        have hdef := raw_local_unitary_error p types period x v hk
        have hb := hU.trans (add_le_add hdef (hallLoc v))
        exact hb.trans (by linarith)
  choose b hb hbinc hbclose using hchoices
  exact ⟨b, hb, hbinc .inc rfl, hbclose⟩

/-- The constant for the complete fixed controller list. It depends only on
its finite expression trees, so it is independent of depth, dimension and period. -/
def controllerConstant (p : Fixed Q ι κ) : ℝ :=
  Real.sqrt (∑ r, (1 + MatrixCompress.size (p.residual r) * 64) ^ 2)

theorem controllerConstant_nonneg (p : Fixed Q ι κ) : 0 ≤ controllerConstant p := Real.sqrt_nonneg _

/-- The exact local types and bounded controller defect on a single level. The
coordinate map uses the original ambient projection and preserves traces. -/
structure LocalLevel (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ)
    (x : Assignment N Q ι κ) (L : RoundedClock x (error p types period x)) (n : ℕ) where
  c : GraphCorner.Coordinates (L.levels.E n)
  model : Local c.dim Q ι κ
  typed : ∀ v, (localKind types v).Valid (Fixed.assignment model (period * 2 ^ n) v)
  near : ∀ v, ‖L.levels.E n * localAssignment period x v * L.levels.E n -
      c.extend (Fixed.assignment model (period * 2 ^ n) v)‖ ≤ 32 * levelError (error p types period x) n
  fixed_error : p.error model (period * 2 ^ n) ≤ controllerConstant p * levelError (error p types period x) n

namespace LocalLevel

variable {p : Fixed Q ι κ} {types : ι → LetterKind} {period n : ℕ}
  {x : Assignment N Q ι κ} {L : RoundedClock x (error p types period x)}

theorem valid (M : LocalLevel p types period x L n) : Fixed.Valid M.model := by
  have h := valid_asLocal types (Fixed.assignment M.model (period * 2 ^ n)) M.typed
  simpa only [show asLocal (Fixed.assignment M.model (period * 2 ^ n)) = M.model by cases M.model; rfl] using h

theorem letter_kind (M : LocalLevel p types period x L n) (l : ι) :
    (types l).localKind.Valid (M.model.X l) := M.typed (.X l)

theorem letter_close (M : LocalLevel p types period x L n) (l : ι) :
    ‖L.levels.E n * x (.local (.X l)) * L.levels.E n - M.c.extend (M.model.X l)‖ ≤
      32 * levelError (error p types period x) n := M.near (.X l)

/-- Apply the fixed controller theorem in the actual level coordinates. -/
theorem printed_row (M : LocalLevel p types period x L n)
    (w : Path (p.control (period * 2 ^ n)) n (period * 2 ^ n)) {t : ℕ} (ht : t < period * 2 ^ n - 1)
    {terms : List (Bool × List ι)} (h : Emits w.script t terms) :
    ‖MatrixPrintWords.eval M.model.X terms‖ ≤
      (818 * (period : ℝ) ^ 7 * controllerConstant p) * 256 ^ n * error p types period x := by
  have hT : ((period * 2 ^ n : ℕ) : ℝ) = (period : ℝ) * (2 : ℝ) ^ n := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have he : p.error M.model (period * 2 ^ n) ≤
      controllerConstant p * (2 : ℝ) ^ n * error p types period x := by
    simpa only [levelError, mul_assoc] using M.fixed_error
  exact p.printed_row_dyadic M.model M.valid w ht h hT he

end LocalLevel

set_option maxHeartbeats 850000 in
/-- The actual compressed system, with uniform error for all controller rows. -/
theorem exists_local_level (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ)
    (hperiod : 0 < period) (x : Assignment N Q ι κ) (hx : (system p types period).Valid x)
    (L : RoundedClock x (error p types period x)) (n : ℕ) : Nonempty (LocalLevel p types period x L n) := by
  obtain ⟨c⟩ := GraphCorner.coordinates (L.levels.E n) (L.levels.projection n)
  obtain ⟨b, hb, hinc, hclose⟩ := coordinate_choice p types period hperiod x hx L n c
  let P := L.levels.E n
  let A := localAssignment period x
  let δ := error p types period x
  let ε := levelError δ n
  let m := asLocal b
  have hδ : 0 ≤ δ := error_nonneg p types period x
  have hε : 0 ≤ ε := by dsimp [ε, levelError]; positivity
  have hδε : δ ≤ ε := error_le_levelError hδ n
  have hm : Fixed.assignment m (period * 2 ^ n) = b := assignment_asLocal b _ hinc
  have hA := localAssignment_contraction types period hperiod x hx
  have herr (v : Fixed.Var Q ι κ) : ‖P * A v - A v * P‖ + ‖P * A v * P - c.extend (b v)‖ ≤ 64 * ε := by
    have hl := L.local_comm p types period x v (hA v) n
    have hs := hclose v
    linarith
  have hrow (r : Fixed.Row Q ι κ) : ‖(p.residual r).eval b‖ ≤
      (1 + MatrixCompress.size (p.residual r) * 64) * ε := by
    have hr := row_le_error p types period x (.controller r)
    rw [eval_controller] at hr
    calc
      _ ≤ ‖(p.residual r).eval A‖ + MatrixCompress.size (p.residual r) * (64 * ε) :=
        MatrixCompress.coordinate_residual_le c A b (64 * ε) hA (fun v => (hb v).contraction) herr _
      _ ≤ ε + MatrixCompress.size (p.residual r) * (64 * ε) :=
        add_le_add (hr.trans hδε) le_rfl
      _ = _ := by ring
  refine ⟨⟨c, m, ?_, ?_, ?_⟩⟩
  · rwa [hm]
  · rwa [hm]
  · unfold Fixed.error controllerConstant
    rw [hm]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hε)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro r _
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity [MatrixCompress.size_nonneg (p.residual r)])).mpr (hrow r)

/-- Recover all controller levels from the original finite rational rows. -/
theorem exists_levels (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ)
    (hperiod : 0 < period) (x : Assignment N Q ι κ) (hx : (system p types period).Valid x) :
    ∃ L : RoundedClock x (error p types period x), ∀ n : ℕ, Nonempty (LocalLevel p types period x L n) := by
  obtain ⟨L⟩ := exists_rounded_clock p types period x hx
  exact ⟨L, exists_local_level p types period hperiod x hx L⟩

#print axioms exists_levels
#print axioms LocalLevel.printed_row

end Networks.MatrixGlobal
