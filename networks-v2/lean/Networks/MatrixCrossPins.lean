import Networks.MatrixCrossCoordinates
import Networks.MatrixRankLocal
import Networks.MatrixPrinted

/-! Read the ambient pin commutators as intertwiners of the exact local letters. -/

noncomputable section

namespace Networks.MatrixCross

open Matrix MatrixClock MatrixProgram
open scoped Matrix Matrix.Norms.Frobenius

variable {N d k : ℕ} {Q ι κ : Type}

private def basePin {D : ℕ} (pins : MatrixRank.Pins d k ι) (X : ι → Mat D) : MatrixRank.Pin d k → Mat D
  | .B j r => MatrixPrinted.sign (X (pins.B j r))
  | .C j r => MatrixPrinted.sign (X (pins.C j r))
  | .U => X pins.U

/-- The selected sign or shift, including its transposed version. -/
def pinMatrix {D : ℕ} (pins : MatrixRank.Pins d k ι) (X : ι → Mat D)
    (pin : MatrixRank.Pin d k) (t : Bool) : Mat D :=
  if t then (basePin pins X pin)ᵀ else basePin pins X pin

@[simp] theorem pinMatrix_B {D : ℕ} (pins : MatrixRank.Pins d k ι) (X : ι → Mat D)
    (j : Fin d) (r : Fin k) : pinMatrix pins X (.B j r) false = MatrixPrinted.sign (X (pins.B j r)) := rfl

@[simp] theorem pinMatrix_C {D : ℕ} (pins : MatrixRank.Pins d k ι) (X : ι → Mat D)
    (j : Fin d) (r : Fin k) : pinMatrix pins X (.C j r) false = MatrixPrinted.sign (X (pins.C j r)) := rfl

@[simp] theorem pinMatrix_U {D : ℕ} (pins : MatrixRank.Pins d k ι) (X : ι → Mat D) :
    pinMatrix pins X .U false = X pins.U := rfl

@[simp] theorem pinMatrix_U_transpose {D : ℕ} (pins : MatrixRank.Pins d k ι) (X : ι → Mat D) :
    pinMatrix pins X .U true = (X pins.U)ᵀ := rfl

private theorem raw_pin_eq (pins : MatrixRank.Pins d k ι) (x : MatrixRank.Assignment N d k Q ι κ)
    (pin : MatrixRank.Pin d k) (t : Bool) :
    MatrixRank.pinValue pins x pin t = pinMatrix pins (fun i => x (.global (.local (.X i)))) pin t := by
  cases pin <;> cases t <;>
    simp [MatrixRank.pinValue, MatrixRank.pinExpr, pinMatrix, basePin, MatrixPrinted.sign, Dove.Expr.eval]

private theorem sign_contraction {D : ℕ} {X : Mat D} (hX : Capacity.Edge.IsProjection X) :
    Contraction (MatrixPrinted.sign X) :=
  (MatrixGlobal.contraction_iff_psd _).2 (Dove.projection_sign hX).1.isContraction

private theorem projection_of_typed {D : ℕ} {X : Mat D} {t : MatrixGlobal.LetterKind}
    (ht : t = .projection) (h : t.localKind.Valid X) : Capacity.Edge.IsProjection X := by
  subst t
  exact h

private theorem pin_contraction {D : ℕ} (pins : MatrixRank.Pins d k ι) (X : ι → Mat D)
    (hX : ∀ i, Contraction (X i)) (hpB : ∀ j r, Capacity.Edge.IsProjection (X (pins.B j r)))
    (hpC : ∀ j r, Capacity.Edge.IsProjection (X (pins.C j r)))
    (pin : MatrixRank.Pin d k) (t : Bool) : Contraction (pinMatrix pins X pin t) := by
  have hbase : Contraction (basePin pins X pin) := by
    cases pin with
    | B j r => exact sign_contraction (hpB j r)
    | C j r => exact sign_contraction (hpC j r)
    | U => exact hX pins.U
  cases t
  · exact hbase
  · exact hbase.transpose

private theorem sign_comm_error (P X : Mat N) :
    ‖P * MatrixPrinted.sign X - MatrixPrinted.sign X * P‖ = 2 * ‖P * X - X * P‖ := by
  have he : P * MatrixPrinted.sign X - MatrixPrinted.sign X * P = (2 : ℝ) • (P * X - X * P) := by
    unfold MatrixPrinted.sign
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Matrix.mul_one, Matrix.one_mul]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem sign_corner_error {P : Mat N} (c : GraphCorner.Coordinates P)
    (X : Mat N) (Y : Mat c.dim) :
    ‖P * MatrixPrinted.sign X * P - c.extend (MatrixPrinted.sign Y)‖ =
      2 * ‖P * X * P - c.extend Y‖ := by
  have hP := MatrixCompress.range_projection c
  have hs : c.extend ((2 : ℝ) • Y) = (2 : ℝ) • c.extend Y := by
    simp only [GraphCorner.Coordinates.extend, Matrix.mul_smul, Matrix.smul_mul]
  have he : P * MatrixPrinted.sign X * P - c.extend (MatrixPrinted.sign Y) =
      (2 : ℝ) • (P * X * P - c.extend Y) := by
    unfold MatrixPrinted.sign
    rw [c.extend_sub, hs, c.extend_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Matrix.mul_one, hP.2]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem transpose_comm_error {P X : Mat N} (hP : Capacity.Edge.IsProjection P) :
    ‖P * Xᵀ - Xᵀ * P‖ = ‖P * X - X * P‖ := by
  rw [norm_sub_rev (P * Xᵀ) (Xᵀ * P), ← Matrix.frobenius_norm_transpose (P * X - X * P),
    transpose_sub, transpose_mul, transpose_mul, hP.1]

private theorem transpose_corner_error {P : Mat N} (c : GraphCorner.Coordinates P)
    (X : Mat N) (Y : Mat c.dim) : ‖P * Xᵀ * P - c.extend Yᵀ‖ = ‖P * X * P - c.extend Y‖ := by
  have hP := MatrixCompress.range_projection c
  rw [c.extend_transpose, ← Matrix.frobenius_norm_transpose (P * X * P - c.extend Y),
    transpose_sub, transpose_mul, transpose_mul, hP.1, Matrix.mul_assoc]

variable [Fintype Q] [Fintype ι] [Fintype κ]

abbrev RankLevel (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind) (period : ℕ)
    (x : MatrixRank.Assignment N d k Q ι κ)
    (L : MatrixGlobal.RoundedClock (MatrixRank.globalAssignment x)
      (MatrixGlobal.error p types period (MatrixRank.globalAssignment x))) (n : ℕ) :=
  MatrixGlobal.LocalLevel p types period (MatrixRank.globalAssignment x) L n

variable {p : Fixed Q ι κ} {types : ι → MatrixGlobal.LetterKind} {period n : ℕ}
  {x : MatrixRank.Assignment N d k Q ι κ}
  {L : MatrixGlobal.RoundedClock (MatrixRank.globalAssignment x)
    (MatrixGlobal.error p types period (MatrixRank.globalAssignment x))}

/-- An ambient branch after restoring the orthogonal matrix in its definition. -/
def roundedBranch (_p : Fixed Q ι κ) (_types : ι → MatrixGlobal.LetterKind) (_period : ℕ)
    (x : MatrixRank.Assignment N d k Q ι κ)
    (L : MatrixGlobal.RoundedClock (MatrixRank.globalAssignment x)
      (MatrixGlobal.error _p _types _period (MatrixRank.globalAssignment x))) (s : Fin 2) : Mat N :=
  clockBranch (x (.global .root)) (L.W s)

theorem roundedBranch_contraction (s : Fin 2) : Contraction (roundedBranch p types period x L s) := by
  have hP : Capacity.Edge.IsProjection (x (.global .root)) := by
    change Capacity.Edge.IsProjection ((MatrixRank.globalAssignment x) .root)
    rw [← L.levels.root]
    exact L.levels.projection 0
  exact (MatrixGlobal.unitary_contraction (L.W s)).mul (contraction_complement hP)

/-- The actual map from the next coordinate space to this one for branch `s`. -/
def branchAt (M : RankLevel p types period x L n) (M' : RankLevel p types period x L (n + 1))
    (s : Fin 2) : Matrix (Fin M.c.dim) (Fin M'.c.dim) ℝ :=
  compressBetween M.c M'.c (roundedBranch p types period x L s)

/-- The actual map from two copies of the next level. -/
def rowAt (M : RankLevel p types period x L n) (M' : RankLevel p types period x L (n + 1)) :
    Matrix (Fin M.c.dim) (Fin M'.c.dim ⊕ Fin M'.c.dim) ℝ := fromCols (branchAt M M' 0) (branchAt M M' 1)

theorem rowAt_norm_grams (pins : MatrixRank.Pins d k ι)
    (M : RankLevel p types period x L n) (M' : RankLevel p types period x L (n + 1)) :
    let Y := rowAt M M'
    let e := levelGramBudget (6 * MatrixRank.error pins p types period x) n
    MatrixTransport.opNorm Y ≤ Real.sqrt 2 ∧ ‖Yᴴ * Y - 1‖ ≤ e ∧ ‖Y * Yᴴ - 1‖ ≤ e := by
  have h := L.grams n
  have hh := coordinateRow_gram_eq M.c M'.c (roundedBranch p types period x L 0) (roundedBranch p types period x L 1)
  have he : levelGramBudget (6 * MatrixGlobal.error p types period (MatrixRank.globalAssignment x)) n ≤
      levelGramBudget (6 * MatrixRank.error pins p types period x) n := by
    unfold levelGramBudget
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (MatrixRank.global_error_le pins p types period x)
      (by norm_num)) (by positivity)
  refine ⟨?_, hh.1.trans_le (h.2.1.trans he), hh.2.trans_le (h.2.2.1.trans he)⟩
  exact coordinateRow_opNorm_le M.c M'.c _ _ (roundedBranch_contraction (L := L) 0)
    (roundedBranch_contraction (L := L) 1)

omit [Fintype Q] [Fintype ι] [Fintype κ] in
private theorem raw_letter_projection (pins : MatrixRank.Pins d k ι)
    (hx : (MatrixRank.system pins p types period).Valid x) (i : ι)
    (hi : types i = .projection) : Capacity.Edge.IsProjection (x (.global (.local (.X i)))) := by
  have h := hx (.global (.local (.X i)))
  change (MatrixGlobal.rawKind (Q := Q) (κ := κ) types (.local (.X i))).Valid _ at h
  simpa only [MatrixGlobal.rawKind, ite_eq_left hi, Dove.Kind.Valid] using h

omit [Fintype Q] [Fintype ι] [Fintype κ] in
private theorem raw_letter_contraction (pins : MatrixRank.Pins d k ι)
    (hx : (MatrixRank.system pins p types period).Valid x) (i : ι) :
    Contraction (x (.global (.local (.X i)))) := MatrixGlobal.kind_contraction (hx (.global (.local (.X i))))

omit [Fintype Q] [Fintype ι] [Fintype κ] in
private theorem raw_pin_contraction (pins : MatrixRank.Pins d k ι) (hpin : pins.Valid types)
    (hx : (MatrixRank.system pins p types period).Valid x) (pin : MatrixRank.Pin d k) (t : Bool) :
    Contraction (MatrixRank.pinValue pins x pin t) := by
  rw [raw_pin_eq]
  exact pin_contraction pins _ (raw_letter_contraction pins hx)
    (fun j r => raw_letter_projection pins hx _ (hpin.1 j r))
    (fun j r => raw_letter_projection pins hx _ (hpin.2.1 j r)) pin t

theorem local_pin_contraction (pins : MatrixRank.Pins d k ι) (hpin : pins.Valid types)
    (M : RankLevel p types period x L n) (pin : MatrixRank.Pin d k) (t : Bool) :
    Contraction (pinMatrix pins M.model.X pin t) :=
  pin_contraction pins _ M.valid.letter
    (fun j r => projection_of_typed (hpin.1 j r) (M.letter_kind (pins.B j r)))
    (fun j r => projection_of_typed (hpin.2.1 j r) (M.letter_kind (pins.C j r))) pin t

private theorem pin_corner_budget (pins : MatrixRank.Pins d k ι)
    (hx : (MatrixRank.system pins p types period).Valid x)
    (M : RankLevel p types period x L n) (pin : MatrixRank.Pin d k) (t : Bool) :
    let P := L.levels.E n
    let X := MatrixRank.pinValue pins x pin t
    let Y := pinMatrix pins M.model.X pin t
    let b := 64 * MatrixGlobal.levelError (MatrixGlobal.error p types period (MatrixRank.globalAssignment x)) n
    ‖P * X - X * P‖ ≤ b ∧ ‖P * X * P - M.c.extend Y‖ ≤ b := by
  let P := L.levels.E n
  let A := fun i => x (.global (.local (.X i)))
  let ε := MatrixGlobal.levelError (MatrixGlobal.error p types period (MatrixRank.globalAssignment x)) n
  have he : 0 ≤ ε := by dsimp [ε, MatrixGlobal.levelError]; positivity [MatrixGlobal.error_nonneg p types period (MatrixRank.globalAssignment x)]
  have hP := L.levels.projection n
  have hcomm (i : ι) : ‖P * A i - A i * P‖ ≤ 26 * ε :=
    L.local_comm p types period (MatrixRank.globalAssignment x) (.X i) (raw_letter_contraction pins hx i) n
  have hclose (i : ι) : ‖P * A i * P - M.c.extend (M.model.X i)‖ ≤ 32 * ε := M.letter_close i
  have hsign (i : ι) : ‖P * MatrixPrinted.sign (A i) - MatrixPrinted.sign (A i) * P‖ ≤ 64 * ε ∧
      ‖P * MatrixPrinted.sign (A i) * P - M.c.extend (MatrixPrinted.sign (M.model.X i))‖ ≤ 64 * ε := by
    rw [sign_comm_error, sign_corner_error]
    constructor <;> linarith [hcomm i, hclose i]
  have hbase : ‖P * basePin pins A pin - basePin pins A pin * P‖ ≤ 64 * ε ∧
      ‖P * basePin pins A pin * P - M.c.extend (basePin pins M.model.X pin)‖ ≤ 64 * ε := by
    cases pin with
    | B j r => exact hsign (pins.B j r)
    | C j r => exact hsign (pins.C j r)
    | U => exact ⟨(hcomm pins.U).trans (by linarith), (hclose pins.U).trans (by linarith)⟩
  simp only [raw_pin_eq]
  cases t
  · exact hbase
  · change ‖P * (basePin pins A pin)ᵀ - (basePin pins A pin)ᵀ * P‖ ≤ 64 * ε ∧
      ‖P * (basePin pins A pin)ᵀ * P - M.c.extend (basePin pins M.model.X pin)ᵀ‖ ≤ 64 * ε
    rw [transpose_comm_error hP, transpose_corner_error]
    exact hbase

private theorem rounded_branch_close (s : Fin 2) :
    ‖roundedBranch p types period x L s - MatrixRank.branchValue x s‖ ≤
      MatrixGlobal.error p types period (MatrixRank.globalAssignment x) := by
  have hP : Capacity.Edge.IsProjection (x (.global .root)) := by
    change Capacity.Edge.IsProjection ((MatrixRank.globalAssignment x) .root)
    rw [← L.levels.root]
    exact L.levels.projection 0
  rw [MatrixRank.branchValue, MatrixGlobal.eval_branch, roundedBranch, clockBranch]
  change ‖(L.W s : Mat N) * (1 - x (.global .root)) - x (.global (.branch s)) * (1 - x (.global .root))‖ ≤ _
  rw [← Matrix.sub_mul]
  exact (mul_right_le (contraction_complement hP) _).trans (L.branch_close s)

/-- The uniform pin error on either compressed branch. -/
def pinTransportBudget (δ : ℝ) (n : ℕ) : ℝ := 400 * MatrixGlobal.levelError δ n

set_option maxHeartbeats 850000 in
/-- Read a `pinCross` row as an intertwiner in the actual level coordinates.
The transposed-pin rows use the same local letters and their adjoints. -/
theorem pin_intertwine (pins : MatrixRank.Pins d k ι) (hpin : pins.Valid types)
    (hx : (MatrixRank.system pins p types period).Valid x)
    (M : RankLevel p types period x L n) (M' : RankLevel p types period x L (n + 1))
    (pin : MatrixRank.Pin d k) (t : Bool) (s : Fin 2) :
    ‖pinMatrix pins M.model.X pin t * branchAt M M' s -
      branchAt M M' s * pinMatrix pins M'.model.X pin t‖ ≤
        pinTransportBudget (MatrixRank.error pins p types period x) n := by
  let P := L.levels.E n
  let P' := L.levels.E (n + 1)
  let X := MatrixRank.pinValue pins x pin t
  let V := roundedBranch p types period x L s
  let Vraw := MatrixRank.branchValue x s
  let A := M.c.extend (pinMatrix pins M.model.X pin t)
  let A' := M'.c.extend (pinMatrix pins M'.model.X pin t)
  let W := P * V * P'
  let δ := MatrixRank.error pins p types period x
  let ε := MatrixGlobal.levelError δ n
  let ε' := MatrixGlobal.levelError δ (n + 1)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hε : 0 ≤ ε := by dsimp [ε, MatrixGlobal.levelError]; positivity
  have hδε : δ ≤ ε := MatrixGlobal.error_le_levelError hδ n
  have hε' : ε' = 2 * ε := by dsimp [ε', ε, MatrixGlobal.levelError]; rw [pow_succ]; ring
  have hP := L.levels.projection n
  have hP' := L.levels.projection (n + 1)
  have hX : Contraction X := raw_pin_contraction pins hpin hx pin t
  have hV : Contraction V := roundedBranch_contraction s
  have hW : Contraction W := ((contraction_projection hP).mul hV).mul (contraction_projection hP')
  have hδg := MatrixRank.global_error_le pins p types period x
  have hb (l : ℕ) : 64 * MatrixGlobal.levelError (MatrixGlobal.error p types period (MatrixRank.globalAssignment x)) l ≤
      64 * MatrixGlobal.levelError δ l := by
    unfold MatrixGlobal.levelError
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδg (by positivity)) (by norm_num)
  have h₀ := pin_corner_budget pins hx M pin t
  have h₁ := pin_corner_budget pins hx M' pin t
  have hc : ‖X * V - V * X‖ ≤ 3 * δ := by
    have hraw := MatrixRank.row_le_error pins p types period x (.pinCross pin s t)
    rw [MatrixRank.eval_pin_cross] at hraw
    change ‖X * Vraw - Vraw * X‖ ≤ δ at hraw
    have hVd : ‖V - Vraw‖ ≤ δ := (rounded_branch_close (p := p) (L := L) s).trans hδg
    have he : X * V - V * X = (X * Vraw - Vraw * X) + (X * (V - Vraw) - (V - Vraw) * X) := by noncomm_ring
    rw [he]
    have ht := (norm_add_le _ _).trans (add_le_add hraw ((norm_sub_le _ _).trans
      (add_le_add ((mul_left_le hX _).trans hVd) ((mul_right_le hX _).trans hVd))))
    linarith
  have hbase : ‖(P * X * P) * W - W * (P' * X * P')‖ ≤ 3 * δ + 64 * ε + 64 * ε' :=
    (compressed_branch_letter_intertwine hP hP' hV X).trans
      (add_le_add (add_le_add hc (h₀.1.trans (hb n))) (h₁.1.trans (hb (n + 1))))
  have ha : ‖A - P * X * P‖ ≤ 64 * ε := by rw [norm_sub_rev]; exact h₀.2.trans (hb n)
  have ha' : ‖A' - P' * X * P'‖ ≤ 64 * ε' := by rw [norm_sub_rev]; exact h₁.2.trans (hb (n + 1))
  have he : A * W - W * A' = ((P * X * P) * W - W * (P' * X * P')) +
      ((A - P * X * P) * W - W * (A' - P' * X * P')) := by noncomm_ring
  rw [norm_between_residual, branchAt, extend_compress_between]
  change ‖A * W - W * A'‖ ≤ 400 * ε
  rw [he]
  have ht := (norm_add_le _ _).trans (add_le_add hbase ((norm_sub_le _ _).trans
    (add_le_add ((mul_right_le hW _).trans ha) ((mul_left_le hW _).trans ha'))))
  linarith

#print axioms pin_intertwine

end Networks.MatrixCross
