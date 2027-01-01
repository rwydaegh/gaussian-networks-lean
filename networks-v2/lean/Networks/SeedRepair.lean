import Networks.MatrixRound
import Networks.DoveOrthogonal
import Mathlib.Data.Matrix.Block

/-! Simultaneous repair of real projections in Frobenius norm. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Networks.SeedRepair

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

/-! Rectangular matrices use the unnormalized Frobenius norm throughout. -/

private theorem left_contraction [DecidableEq b] (A : Matrix a b ℝ) (X : Matrix b c ℝ)
    (hA : (1 - Aᵀ * A).PosSemidef) : ‖A * X‖ ≤ ‖X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := (hA.conjTranspose_mul_mul_same X).trace_nonneg
  simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    trace_sub, Matrix.mul_assoc] at h
  simp only [Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial,
    transpose_mul, Matrix.mul_assoc]
  linarith

private theorem right_contraction [DecidableEq b] (X : Matrix a b ℝ) (A : Matrix b c ℝ)
    (hA : (1 - A * Aᵀ).PosSemidef) : ‖X * A‖ ≤ ‖X‖ := by
  rw [← frobenius_norm_transpose (X * A), transpose_mul, ← frobenius_norm_transpose X]
  exact left_contraction Aᵀ Xᵀ (by rwa [transpose_transpose])

private theorem left_isometry [DecidableEq b] (A : Matrix a b ℝ) (X : Matrix b c ℝ)
    (hA : Aᵀ * A = 1) : ‖A * X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial, transpose_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul]

private theorem right_isometry [DecidableEq b] (X : Matrix a b ℝ) (A : Matrix b c ℝ)
    (hA : A * Aᵀ = 1) : ‖X * A‖ = ‖X‖ := by
  rw [← frobenius_norm_transpose (X * A), transpose_mul, ← frobenius_norm_transpose X]
  exact left_isometry Aᵀ Xᵀ (by rwa [transpose_transpose])

private theorem projection_psd [DecidableEq a] {P : Matrix a a ℝ}
    (hP : Capacity.Edge.IsProjection P) : P.PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, hP.1, hP.2] using
    posSemidef_conjTranspose_mul_self P

private theorem projection_left [DecidableEq a] {P : Matrix a a ℝ}
    (hP : Capacity.Edge.IsProjection P) (X : Matrix a b ℝ) : ‖P * X‖ ≤ ‖X‖ := by
  apply left_contraction
  rw [hP.1, hP.2]
  exact projection_psd (Capacity.Edge.complement_projection P hP)

private theorem projection_right [DecidableEq b] {P : Matrix b b ℝ}
    (hP : Capacity.Edge.IsProjection P) (X : Matrix a b ℝ) : ‖X * P‖ ≤ ‖X‖ := by
  apply right_contraction
  rw [hP.1, hP.2]
  exact projection_psd (Capacity.Edge.complement_projection P hP)

private theorem isometry_projection [DecidableEq a] [DecidableEq b] (V : Matrix a b ℝ)
    (hV : Vᵀ * V = 1) : Capacity.Edge.IsProjection (V * Vᵀ) := by
  refine ⟨by simp, ?_⟩
  rw [Matrix.mul_assoc V, ← Matrix.mul_assoc _ V, hV, Matrix.one_mul]

private theorem left_adjoint [DecidableEq a] [DecidableEq b] (V : Matrix a b ℝ)
    (hV : Vᵀ * V = 1) (X : Matrix a c ℝ) : ‖Vᵀ * X‖ ≤ ‖X‖ := by
  apply left_contraction
  rw [transpose_transpose]
  exact projection_psd (Capacity.Edge.complement_projection _ (isometry_projection V hV))

private theorem right_restrict [DecidableEq b] [DecidableEq c] (V : Matrix b c ℝ)
    (hV : Vᵀ * V = 1) (X : Matrix a b ℝ) : ‖X * V‖ ≤ ‖X‖ := by
  apply right_contraction
  exact projection_psd (Capacity.Edge.complement_projection _ (isometry_projection V hV))

private theorem sq_entries (X : Matrix a b ℝ) : ‖X‖ ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private theorem commutator_projection [DecidableEq a] [DecidableEq b]
    (V : Matrix a b ℝ) (hV : Vᵀ * V = 1) (D : Matrix a a ℝ) (P : Matrix b b ℝ)
    (hD : Dᵀ = D) (hP : Pᵀ = P) :
    ‖D * (V * Vᵀ) - (V * Vᵀ) * D‖ ≤ 2 * ‖D * V - V * P‖ := by
  let E := D * V - V * P
  have ht : Eᵀ = Vᵀ * D - P * Vᵀ := by simp [E, hD, hP]
  have he : D * (V * Vᵀ) - (V * Vᵀ) * D = E * Vᵀ - V * Eᵀ := by
    rw [ht]
    dsimp [E]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [he]
  calc
    _ ≤ ‖E * Vᵀ‖ + ‖V * Eᵀ‖ := norm_sub_le _ _
    _ = _ := by
      rw [left_isometry V _ hV, right_isometry E Vᵀ (by rwa [transpose_transpose]),
        frobenius_norm_transpose]
      ring

/-! The dilation stacks the two outcomes of each successive projection test. -/

@[reducible] private def Word : ℕ → Type
  | 0 => Unit
  | k + 1 => Bool × Word k

private instance (k : ℕ) : Fintype (Word k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih => exact inferInstanceAs (Fintype (Bool × Word k))

private instance (k : ℕ) : DecidableEq (Word k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ k ih => exact inferInstanceAs (DecidableEq (Bool × Word k))

private def zeroWord : (k : ℕ) → Word k
  | 0 => ()
  | k + 1 => (false, zeroWord k)

private def bit : {k : ℕ} → Fin k → Word k → Bool
  | _k + 1, i, w => Fin.cases w.1 (fun j => bit j w.2) i

private theorem word_eq {k : ℕ} {u v : Word k} (h : ∀ i, bit i u = bit i v) : u = v := by
  induction k with
  | zero => exact Subsingleton.elim (α := Unit) u v
  | succ k ih =>
    apply Prod.ext
    · simpa [bit] using h 0
    · exact ih (fun i => by simpa [bit] using h i.succ)

variable {n w : Type*} [Fintype n] [DecidableEq n] [Fintype w]

private def outcome (P : Matrix n n ℝ) (t : Bool) : Matrix n n ℝ :=
  if t then P else 1 - P

private theorem outcome_proj (P : Matrix n n ℝ) (hP : Capacity.Edge.IsProjection P) (t : Bool) :
    Capacity.Edge.IsProjection (outcome P t) := by
  cases t
  · simpa [outcome] using Capacity.Edge.complement_projection P hP
  · simpa [outcome] using hP

omit [Fintype n] in
private theorem sum_outcome (P : Matrix n n ℝ) : ∑ t : Bool, outcome P t = 1 := by
  simp [outcome]

private def stack (W : Bool → Matrix (w × n) a ℝ) : Matrix ((Bool × w) × n) a ℝ :=
  fun r j => W r.1.1 (r.1.2, r.2) j

omit [Fintype a] [Fintype n] [DecidableEq n] [Fintype w] in
private theorem stack_sub (X Y : Bool → Matrix (w × n) a ℝ) :
    stack X - stack Y = stack (fun t => X t - Y t) := rfl

omit [Fintype a] [Fintype n] [DecidableEq n] [Fintype w] in
private theorem stack_add (X Y : Bool → Matrix (w × n) a ℝ) :
    stack X + stack Y = stack (fun t => X t + Y t) := rfl

omit [Fintype b] [Fintype n] [DecidableEq n] [Fintype w] in
private theorem stack_mul (W : Bool → Matrix (w × n) a ℝ) (X : Matrix a b ℝ) :
    stack W * X = stack (fun t => W t * X) := rfl

omit [DecidableEq n] in
private theorem sum_stack {R : Type*} [AddCommMonoid R]
    (f : Bool → (w × n) → R) :
    (∑ r : (Bool × w) × n, f r.1.1 (r.1.2, r.2)) = ∑ t, ∑ i, f t i := by
  simp only [Fintype.sum_prod_type]

omit [Fintype a] [DecidableEq n] in
private theorem stack_gram (W : Bool → Matrix (w × n) a ℝ) :
    (stack W)ᵀ * stack W = ∑ t, (W t)ᵀ * W t := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, stack]
  exact sum_stack (fun t r => W t r i * W t r j)

omit [DecidableEq n] in
private theorem stack_sq (W : Bool → Matrix (w × n) a ℝ) :
    ‖stack W‖ ^ 2 = ∑ t, ‖W t‖ ^ 2 := by
  simp only [sq_entries, stack]
  exact sum_stack (fun t r => ∑ j, (W t r j) ^ 2)

private theorem stack_outcome_norm (P : Matrix n n ℝ) (hP : Capacity.Edge.IsProjection P)
    (X : Matrix (w × n) n ℝ) : ‖stack (fun t => X * outcome P t)‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [stack_sq, Gram.frobenius_sq_eq_trace]
  simp only [Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial, transpose_mul]
  have he (t : Bool) : (((outcome P t)ᵀ * Xᵀ) * (X * outcome P t)).trace =
      ((Xᵀ * X) * outcome P t).trace := by
    rw [(outcome_proj P hP t).1, Matrix.mul_assoc, Matrix.trace_mul_comm (outcome P t),
      ← Matrix.mul_assoc Xᵀ X, Matrix.mul_assoc _ (outcome P t), (outcome_proj P hP t).2]
  simp only [he]
  rw [← Matrix.trace_sum, ← Finset.mul_sum, sum_outcome, Matrix.mul_one]

private def dilation : {k : ℕ} → (Fin k → Matrix n n ℝ) → Matrix (Word k × n) n ℝ
  | 0, _ => fun r j => (1 : Matrix n n ℝ) r.2 j
  | _k + 1, P => stack (fun t => dilation (fun i => P i.succ) * outcome (P 0) t)

private theorem dilation_gram {k : ℕ} (P : Fin k → Matrix n n ℝ)
    (hP : ∀ i, Capacity.Edge.IsProjection (P i)) : (dilation P)ᵀ * dilation P = 1 := by
  induction k with
  | zero =>
    ext i j
    change (∑ r : Unit × n, (1 : Matrix n n ℝ) r.2 i * (1 : Matrix n n ℝ) r.2 j) = (1 : Matrix n n ℝ) i j
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    exact congrFun (congrFun (show (1 : Matrix n n ℝ)ᵀ * 1 = 1 by simp) i) j
  | succ k ih =>
    let X := dilation (fun i => P i.succ)
    have hX : Xᵀ * X = 1 := ih _ (fun i => hP i.succ)
    change (stack (fun t => X * outcome (P 0) t))ᵀ * stack (fun t => X * outcome (P 0) t) = 1
    rw [stack_gram, ← sum_outcome (P 0)]
    apply Finset.sum_congr rfl
    intro t _
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hX, Matrix.one_mul,
      (outcome_proj _ (hP 0) t).1, (outcome_proj _ (hP 0) t).2]

private def bitProjection {k : ℕ} (i : Fin k) : Matrix (Word k × n) (Word k × n) ℝ :=
  diagonal (fun r => if bit i r.1 then 1 else 0)

omit [Fintype a] in
private theorem bitProjection_left {k : ℕ} (i : Fin k) (X : Matrix (Word k × n) a ℝ)
    (r : Word k × n) (j : a) :
    (bitProjection (n := n) i * X) r j = (if bit i r.1 then 1 else 0) * X r j := by
  rw [bitProjection, diagonal_mul]

private theorem bitProjection_proj {k : ℕ} (i : Fin k) :
    Capacity.Edge.IsProjection (bitProjection (n := n) i) := by
  refine ⟨diagonal_transpose _, ?_⟩
  rw [bitProjection, diagonal_mul_diagonal]
  congr 1
  funext r
  cases bit i r.1 <;> simp

private theorem dilation_intertwine {k : ℕ} (P : Fin k → Matrix n n ℝ)
    (hP : ∀ i, Capacity.Edge.IsProjection (P i)) (ε : ℝ) (hε : 0 ≤ ε)
    (hcomm : ∀ i j, ‖P i * P j - P j * P i‖ ≤ ε) (i : Fin k) :
    ‖bitProjection i * dilation P - dilation P * P i‖ ≤ 2 * (k : ℝ) * ε := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    let X := dilation (fun i => P i.succ)
    let F := outcome (P 0)
    have hX : Xᵀ * X = 1 := dilation_gram _ (fun i => hP i.succ)
    change ‖bitProjection (n := n) i * stack (fun t => X * F t) -
      stack (fun t => X * F t) * P i‖ ≤ _
    refine Fin.cases ?_ (fun i => ?_) i
    · have hzero : bitProjection (n := n) (0 : Fin (k + 1)) * stack (fun t => X * F t) =
          stack (fun t => X * F t) * P 0 := by
        rw [stack_mul]
        ext r j
        rw [bitProjection_left]
        obtain ⟨⟨t, w⟩, l⟩ := r
        cases t
        · have hz : (1 - P 0) * P 0 = 0 := by rw [sub_mul, one_mul, (hP 0).2, sub_self]
          simp [bit, stack, F, outcome, Matrix.mul_assoc, hz]
        · simp [bit, stack, F, outcome, Matrix.mul_assoc, (hP 0).2]
      rw [hzero, sub_self, norm_zero]
      positivity
    · let E := bitProjection (n := n) i * X - X * P i.succ
      let C := fun t => P i.succ * F t - F t * P i.succ
      have hl : bitProjection (n := n) i.succ * stack (fun t => X * F t) =
          stack (fun t => (bitProjection (n := n) i * X) * F t) := by
        ext r j
        rw [bitProjection_left]
        change (if bit i r.1.2 then 1 else 0) * (X * F r.1.1) (r.1.2, r.2) j =
          ((bitProjection (n := n) i * X) * F r.1.1) (r.1.2, r.2) j
        rw [Matrix.mul_assoc, bitProjection_left]
      rw [hl, stack_mul, stack_sub]
      have hs : (fun t => (bitProjection (n := n) i * X) * F t - X * F t * P i.succ) =
          fun t => E * F t + X * C t := by
        funext t
        dsimp only [E, C]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      rw [hs, ← stack_add]
      have hc (t : Bool) : ‖C t‖ ≤ ε := by
        cases t
        · have hneg : C false = P 0 * P i.succ - P i.succ * P 0 := by
            dsimp [C, F, outcome]
            simp only [mul_sub, sub_mul, mul_one, one_mul]
            abel
          rw [hneg]
          exact hcomm 0 i.succ
        · exact hcomm i.succ 0
      have hstack : ‖stack (fun t => X * C t)‖ ≤ 2 * ε := by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        simp only [stack_sq, left_isometry X _ hX, Fintype.sum_bool]
        nlinarith [(sq_le_sq₀ (norm_nonneg _) hε).mpr (hc false),
          (sq_le_sq₀ (norm_nonneg _) hε).mpr (hc true), sq_nonneg ε]
      have he : ‖E‖ ≤ 2 * (k : ℝ) * ε :=
        ih (fun j => P j.succ) (fun j => hP j.succ) (fun j l => hcomm j.succ l.succ) i
      refine (norm_add_le _ _).trans ?_
      rw [stack_outcome_norm _ (hP 0) E, Nat.cast_succ]
      linarith

/-! Pinching removes entries between distinct outcome words. -/

private def block [DecidableEq w] (A : w → Matrix n n ℝ) :
    Matrix (w × n) (w × n) ℝ :=
  (blockDiagonal A).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

omit [Fintype n] [DecidableEq n] [Fintype w] in
private theorem block_apply [DecidableEq w] (A : w → Matrix n n ℝ) (r s : w × n) :
    block A r s = if r.1 = s.1 then A r.1 r.2 s.2 else 0 := rfl

omit [DecidableEq n] in
private theorem block_mul [DecidableEq w] (A B : w → Matrix n n ℝ) :
    block A * block B = block (fun t => A t * B t) := by
  unfold block
  rw [Matrix.submatrix_mul_equiv, blockDiagonal_mul]

omit [Fintype n] [DecidableEq n] [Fintype w] in
private theorem block_transpose [DecidableEq w] (A : w → Matrix n n ℝ) :
    (block A)ᵀ = block (fun t => (A t)ᵀ) := by
  rw [block, transpose_submatrix, blockDiagonal_transpose]
  rfl

omit [Fintype n] [Fintype w] in
private theorem block_one [DecidableEq w] :
    block (fun _ : w => (1 : Matrix n n ℝ)) = 1 := by
  unfold block
  rw [show blockDiagonal (fun _ : w => (1 : Matrix n n ℝ)) = 1 from blockDiagonal_one,
    submatrix_one_equiv]

omit [Fintype n] [Fintype w] in
private theorem block_diagonal [DecidableEq w] (d : w → n → ℝ) :
    block (fun t => diagonal (d t)) = diagonal (fun r => d r.1 r.2) := by
  unfold block
  rw [blockDiagonal_diagonal]
  ext r s
  by_cases h : r = s
  · subst s
    simp
  · simp [h]

private def pinch [DecidableEq w] (R : Matrix (w × n) (w × n) ℝ) :=
  block (fun t => R.submatrix (fun j => (t, j)) (fun j => (t, j)))

private theorem pinch_dist {k : ℕ} (R : Matrix (Word k × n) (Word k × n) ℝ) :
    ‖R - pinch R‖ ≤ ∑ i : Fin k, ‖bitProjection i * R - R * bitProjection i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _)
  let C (i : Fin k) : Matrix (Word k × n) (Word k × n) ℝ :=
    bitProjection (n := n) i * R - R * bitProjection (n := n) i
  let f (i : Fin k) (x y : Word k × n) : ℝ := (C i x y) ^ 2
  simp only [sq_entries]
  change _ ≤ ∑ i, ∑ x, ∑ y, f i x y
  have hs : (∑ i, ∑ x, ∑ y, f i x y) = ∑ x, ∑ y, ∑ i, f i x y := by
    calc
      _ = ∑ x, ∑ i, ∑ y, f i x y := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hs]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  by_cases h : x.1 = y.1
  · rw [Matrix.sub_apply, pinch, block_apply, ite_eq_left h, submatrix_apply]
    have he : (x.1, y.2) = y := Prod.ext h rfl
    rw [he, Prod.eta, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hb : ∃ i : Fin k, bit i x.1 ≠ bit i y.1 := by
      by_contra! h'
      exact h (word_eq h')
    obtain ⟨i, hi⟩ := hb
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => f i x y)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    dsimp only [f, C]
    rw [Matrix.sub_apply, pinch, block_apply, ite_eq_right h, sub_zero, Matrix.sub_apply,
      bitProjection_left, bitProjection, Matrix.mul_diagonal]
    cases hx : bit i x.1 <;> cases hy : bit i y.1
    · exact (hi (hx.trans hy.symm)).elim
    · simp
    · simp
    · exact (hi (hx.trans hy.symm)).elim

private theorem orthogonal_conj_norm [DecidableEq a] (U X : Matrix a a ℝ)
    (hU : Dove.IsOrthogonal U) : ‖U * X * Uᵀ‖ = ‖X‖ := by
  rw [right_isometry _ _ (show Uᵀ * (Uᵀ)ᵀ = 1 by simpa only [transpose_transpose] using (show Uᵀ * U = 1 from hU)), left_isometry _ _ hU]

private theorem orthogonal_conj_trace [DecidableEq a] (U X : Matrix a a ℝ)
    (hU : Dove.IsOrthogonal U) : (U * X * Uᵀ).trace = X.trace := by
  rw [Matrix.trace_mul_comm _ Uᵀ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

private theorem block_spectral [DecidableEq w] (R : Matrix (w × n) (w × n) ℝ)
    (hR : Rᵀ = R) : ∃ (U : Matrix (w × n) (w × n) ℝ) (d : w × n → ℝ),
    Dove.IsOrthogonal U ∧ pinch R = U * diagonal d * Uᵀ ∧
    ∀ x y, x.1 ≠ y.1 → U x y = 0 := by
  let B (t : w) := R.submatrix (fun j => (t, j)) (fun j => (t, j))
  have hB (t : w) : (B t).IsHermitian := by
    change (B t)ᴴ = B t
    rw [conjTranspose_eq_transpose_of_trivial]
    dsimp only [B]
    rw [transpose_submatrix, hR]
  let W (t : w) : Matrix n n ℝ := (hB t).eigenvectorUnitary
  let d (r : w × n) := (hB r.1).eigenvalues r.2
  refine ⟨block W, d, ?_, ?_, ?_⟩
  · change (block W)ᵀ * block W = 1
    rw [block_transpose, block_mul, ← block_one]
    congr 1
    funext t
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self (hB t).eigenvectorUnitary
  · rw [← block_diagonal (fun t => (hB t).eigenvalues), block_transpose, block_mul, block_mul]
    change block B = _
    apply congrArg block
    funext t
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp, W] using (hB t).spectral_theorem
  · intro x y h
    rw [block_apply, ite_eq_right h]

/-! Threshold rounding and same-rank coordinate selection in the block eigenbasis. -/

private def mask [DecidableEq a] (S : Finset a) : Matrix a a ℝ :=
  diagonal (fun i => if i ∈ S then 1 else 0)

private theorem mask_proj [DecidableEq a] (S : Finset a) : Capacity.Edge.IsProjection (mask S) := by
  refine ⟨diagonal_transpose _, ?_⟩
  rw [mask, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i ∈ S <;> simp [h]

private theorem mask_trace [DecidableEq a] (S : Finset a) : (mask S).trace = S.card := by
  simp [mask, trace_diagonal]

private theorem diag_distance [DecidableEq a] (d : a → ℝ) (Z : Matrix a a ℝ)
    (hZ : Capacity.Edge.IsProjection Z) :
    ‖Z - diagonal d‖ ^ 2 = (diagonal d * diagonal d).trace +
      ∑ i, (1 - 2 * d i) * Z i i := by
  rw [Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial, transpose_sub,
    hZ.1, diagonal_transpose, sub_mul, mul_sub, mul_sub, hZ.2]
  simp only [trace_sub, trace_mul_comm (diagonal d) Z]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  simp only [mul_comm (d _) (Z _ _)]
  ring

private theorem threshold_nearest [DecidableEq a] (d : a → ℝ) (Z : Matrix a a ℝ)
    (hZ : Capacity.Edge.IsProjection Z) :
    ‖mask (Finset.univ.filter fun i => 1 / 2 < d i) - diagonal d‖ ≤ ‖Z - diagonal d‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [diag_distance _ _ (mask_proj _), diag_distance _ _ hZ]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  have h0 : 0 ≤ Z i i := (projection_psd hZ).diag_nonneg
  have h1 : Z i i ≤ 1 := by
    have h := (projection_psd (Capacity.Edge.complement_projection Z hZ)).diag_nonneg (i := i)
    simpa [sub_nonneg] using h
  simp only [mask, diagonal_apply_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : 1 / 2 < d i
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonpos_left h1 (show 1 - 2 * d i ≤ 0 by linarith)
  · rw [ite_eq_right h, mul_zero]
    exact mul_nonneg (show 0 ≤ 1 - 2 * d i by linarith) h0

private theorem mask_distance_subset [DecidableEq a] {S T : Finset a} (h : S ⊆ T) :
    ‖mask T - mask S‖ ^ 2 = (T.card : ℝ) - S.card := by
  have hmul : mask T * mask S = mask S := by
    rw [mask, mask, diagonal_mul_diagonal]
    change diagonal _ = diagonal _
    congr 1
    funext i
    by_cases hi : i ∈ S
    · simp [hi, h hi]
    · simp [hi]
  have hmul' : mask S * mask T = mask S := by
    simpa only [transpose_mul, (mask_proj S).1, (mask_proj T).1] using
      congrArg Matrix.transpose hmul
  rw [Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial, transpose_sub,
    (mask_proj T).1, (mask_proj S).1, sub_mul, mul_sub, mul_sub, (mask_proj T).2,
    (mask_proj S).2, hmul, hmul', trace_sub, trace_sub, trace_sub, mask_trace, mask_trace]
  ring

private theorem exists_mask_rank [DecidableEq a] (S : Finset a) (d : ℕ)
    (hd : d ≤ Fintype.card a) : ∃ T : Finset a,
      T.card = d ∧ ‖mask T - mask S‖ ^ 2 = |(d : ℝ) - S.card| := by
  by_cases h : d ≤ S.card
  · obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq h
    refine ⟨T, hT, ?_⟩
    rw [norm_sub_rev, mask_distance_subset hTS, hT, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast h)
  · have hs : S.card ≤ d := by omega
    obtain ⟨W, hW, hWcard⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ \ S) (n := d - S.card) (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
        exact Nat.sub_le_sub_right hd _)
    have hSW : Disjoint S W := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hxW
      exact (Finset.mem_sdiff.mp (hW hxW)).2 hx
    let T := S ∪ W
    have hT : T.card = d := by
      change (S ∪ W).card = d
      rw [Finset.card_union_of_disjoint hSW, hWcard]
      omega
    refine ⟨T, hT, ?_⟩
    rw [mask_distance_subset (show S ⊆ T from Finset.subset_union_left), hT,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hs))]

private theorem exists_inclusion [DecidableEq a] (S : Finset a) (hS : S.card = Fintype.card n) :
    ∃ M : Matrix a n ℝ, Mᵀ * M = 1 ∧ M * Mᵀ = mask S := by
  let e : n ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hS])
  let M : Matrix a n ℝ := Matrix.of fun i j => if i = (e j).val then 1 else 0
  refine ⟨M, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, transpose_apply, M, of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
    simp only [Subtype.coe_inj, e.injective.eq_iff]
  · ext i j
    simp only [Matrix.mul_apply, transpose_apply, M, of_apply, mask, diagonal_apply]
    by_cases hi : i ∈ S
    · obtain ⟨k, hk⟩ := e.surjective ⟨i, hi⟩
      have he (l : n) : i = (e l).val ↔ l = k := by
        rw [← show (e k).val = i from congrArg Subtype.val hk, Subtype.coe_inj, e.injective.eq_iff,
          eq_comm]
      simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hi]
      simp only [show (e k).val = i from congrArg Subtype.val hk, eq_comm]
    · have he (l : n) : i ≠ (e l).val := fun hl => hi (hl ▸ (e l).property)
      simp [he, hi]

/-! The polar factor of the square overlap aligns the two isometries. -/

private theorem exists_aligned_isometry [DecidableEq a] [Nonempty n]
    (V M : Matrix a n ℝ) (hV : Vᵀ * V = 1) (hM : Mᵀ * M = 1) :
    ∃ J : Matrix a n ℝ, Jᵀ * J = 1 ∧ J * Jᵀ = M * Mᵀ ∧
      ‖V - J‖ ≤ 2 * ‖V * Vᵀ - M * Mᵀ‖ := by
  let X := Mᵀ * V
  obtain ⟨O, hO, hdist⟩ := Dove.exists_orthogonal_rounding X
  have hOn : Oᵀ * O = 1 := hO
  have hOt : O * Oᵀ = 1 := by
    simpa only [transpose_transpose] using (show (Oᵀ)ᵀ * Oᵀ = 1 from hO.transpose)
  let J := M * O
  refine ⟨J, ?_, ?_, ?_⟩
  · dsimp [J]
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM, Matrix.one_mul, hOn]
  · dsimp [J]
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O, hOt, Matrix.one_mul]
  have hcard : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [Capacity.Edge.sqNorm, Capacity.Edge.tau] at hdist
  have hround : ‖X - O‖ ≤ ‖Xᵀ * X - 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial] using
      (div_le_div_iff_of_pos_right hcard).mp hdist
  have hX : Xᵀ * X - 1 = Vᵀ * ((M * Mᵀ - V * Vᵀ) * V) := by
    rw [show X = Mᵀ * V from rfl, transpose_mul, transpose_transpose, Matrix.sub_mul,
      Matrix.mul_sub]
    simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hXdist : ‖Xᵀ * X - 1‖ ≤ ‖V * Vᵀ - M * Mᵀ‖ := by
    rw [hX, norm_sub_rev (V * Vᵀ)]
    exact (left_adjoint V hV _).trans (right_restrict V hV _)
  have hpart : V - J = (V * Vᵀ - M * Mᵀ) * V + M * (X - O) := by
    dsimp only [J, X]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hV, Matrix.mul_one]
    abel
  rw [hpart]
  calc
    _ ≤ ‖(V * Vᵀ - M * Mᵀ) * V‖ + ‖M * (X - O)‖ := norm_add_le _ _
    _ ≤ ‖V * Vᵀ - M * Mᵀ‖ + ‖V * Vᵀ - M * Mᵀ‖ := by
      rw [left_isometry M _ hM]
      exact add_le_add (right_restrict V hV _) (hround.trans hXdist)
    _ = _ := by ring

private theorem bitProjection_comm_block {k : ℕ} (i : Fin k)
    (U : Matrix (Word k × n) (Word k × n) ℝ) (hU : ∀ x y, x.1 ≠ y.1 → U x y = 0) :
    Commute (bitProjection i) U := by
  ext x y
  rw [bitProjection_left, bitProjection, Matrix.mul_diagonal]
  by_cases h : x.1 = y.1
  · rw [h, mul_comm]
  · rw [hU _ _ h, mul_zero, zero_mul]

private theorem diagonals_commute [DecidableEq a] (d e : a → ℝ) :
    Commute (diagonal d) (diagonal e) := by
  change diagonal d * diagonal e = diagonal e * diagonal d
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private theorem compression_error [DecidableEq a] (V J : Matrix a n ℝ)
    (hV : Vᵀ * V = 1) (hJ : Jᵀ * J = 1) (D : Matrix a a ℝ)
    (hD : Capacity.Edge.IsProjection D) (P : Matrix n n ℝ) :
    ‖P - Jᵀ * D * J‖ ≤ ‖D * V - V * P‖ + 2 * ‖V - J‖ := by
  have he : P - Jᵀ * D * J =
      Vᵀ * (V * P - D * V) + (Vᵀ - Jᵀ) * D * V + Jᵀ * (D * (V - J)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
    abel
  have h1 : ‖Vᵀ * (V * P - D * V)‖ ≤ ‖D * V - V * P‖ := by
    rw [norm_sub_rev (D * V)]
    exact left_adjoint V hV _
  have h2 : ‖(Vᵀ - Jᵀ) * D * V‖ ≤ ‖V - J‖ := by
    rw [← frobenius_norm_transpose (V - J), transpose_sub]
    exact (right_restrict V hV _).trans (projection_right hD _)
  have h3 : ‖Jᵀ * (D * (V - J))‖ ≤ ‖V - J‖ :=
    (left_adjoint J hJ _).trans (projection_left hD _)
  rw [he]
  have h := (norm_add_le (Vᵀ * (V * P - D * V) + (Vᵀ - Jᵀ) * D * V)
    (Jᵀ * (D * (V - J)))).trans
      (add_le_add_left (norm_add_le _ _) _)
  linarith

private theorem norm_triangle (X Y Z : Matrix a b ℝ) :
    ‖X - Y‖ ≤ ‖X - Z‖ + ‖Y - Z‖ := by
  rw [norm_sub_rev Y Z]
  exact norm_sub_le_norm_sub_add_norm_sub X Z Y

set_option maxHeartbeats 1000000 in
/-- A finite family of almost-commuting orthogonal projections on one real
coordinate space admits simultaneous repair on the same space. -/
theorem exists_commuting_projections {s : ℕ} (P : Fin s → Matrix n n ℝ)
    (hP : ∀ i, Capacity.Edge.IsProjection (P i)) (ε : ℝ) (hε : 0 ≤ ε)
    (hcomm : ∀ i j, ‖P i * P j - P j * P i‖ ≤ ε) :
    ∃ Q : Fin s → Matrix n n ℝ, (∀ i, Capacity.Edge.IsProjection (Q i)) ∧
      (∀ i j, Commute (Q i) (Q j)) ∧ ∀ i, ‖P i - Q i‖ ≤ 100 * (s : ℝ)^2 * ε := by
  classical
  by_cases hn : Nonempty n
  swap
  · let hEmpty : IsEmpty n := not_nonempty_iff.mp hn
    exact ⟨P, hP, fun i j => Subsingleton.elim _ _, fun i => by simp; positivity⟩
  let V := dilation P
  let D (i : Fin s) := bitProjection (n := n) i
  let R := V * Vᵀ
  let δ := ‖R - pinch R‖
  have hV : Vᵀ * V = 1 := dilation_gram P hP
  have hR : Capacity.Edge.IsProjection R := isometry_projection V hV
  have hinter (i : Fin s) : ‖D i * V - V * P i‖ ≤ 2 * (s : ℝ) * ε :=
    dilation_intertwine P hP ε hε hcomm i
  have hD (i) : Capacity.Edge.IsProjection (D i) := bitProjection_proj i
  have hδ : δ ≤ 4 * (s : ℝ)^2 * ε := by
    refine (pinch_dist R).trans ?_
    calc
      _ ≤ ∑ _ : Fin s, 4 * (s : ℝ) * ε := by
        apply Finset.sum_le_sum
        intro i _
        have h := commutator_projection V hV (D i) (P i) (hD i).1 (hP i).1
        dsimp only [R]
        linarith [hinter i]
      _ = _ := by simp; ring
  obtain ⟨U, d, hU, hdiag, hblock⟩ := block_spectral R hR.1
  have hU1 : Uᵀ * U = 1 := hU
  have hU2 : U * Uᵀ = 1 := by
    simpa only [transpose_transpose] using (show (Uᵀ)ᵀ * Uᵀ = 1 from hU.transpose)
  let W := Uᵀ * V
  let Z := W * Wᵀ
  have hW : Wᵀ * W = 1 := by
    dsimp only [W]
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      hU2, Matrix.one_mul, hV]
  have hZ : Capacity.Edge.IsProjection Z := isometry_projection W hW
  have hZtrace : Z.trace = (Fintype.card n : ℝ) := by
    dsimp only [Z]
    rw [Matrix.trace_mul_comm, hW, Matrix.trace_one]
  have hZnorm : ‖Z - diagonal d‖ = δ := by
    have he : U * (Z - diagonal d) * Uᵀ = R - pinch R := by
      rw [hdiag]
      dsimp only [W, Z]
      simp only [Matrix.mul_sub, Matrix.sub_mul, transpose_mul, transpose_transpose]
      have hr : U * (Uᵀ * V * (Vᵀ * U)) * Uᵀ = R := by
        calc
          _ = ((U * Uᵀ) * V) * (Vᵀ * (U * Uᵀ)) := by simp only [Matrix.mul_assoc]
          _ = R := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      rw [hr]
    rw [← orthogonal_conj_norm U _ hU, he]
  have hWerr (i : Fin s) : ‖D i * W - W * P i‖ ≤ 2 * (s : ℝ) * ε := by
    have ht (x y) (h : x.1 ≠ y.1) : Uᵀ x y = 0 := hblock y x h.symm
    have hc : D i * Uᵀ = Uᵀ * D i := (bitProjection_comm_block i Uᵀ ht).eq
    have he : D i * W - W * P i = Uᵀ * (D i * V - V * P i) := by
      dsimp only [W]
      rw [← Matrix.mul_assoc (D i), hc, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    rw [he, left_isometry _ _ (by rwa [transpose_transpose])]
    exact hinter i
  let S : Finset (Word s × n) := Finset.univ.filter fun i => 1 / 2 < d i
  have hS : ‖Z - mask S‖ ≤ 2 * δ := by
    calc
      _ ≤ ‖Z - diagonal d‖ + ‖mask S - diagonal d‖ := norm_triangle Z (mask S) (diagonal d)
      _ ≤ ‖Z - diagonal d‖ + ‖Z - diagonal d‖ :=
        add_le_add_right (threshold_nearest d Z hZ) _
      _ = _ := by rw [hZnorm]; ring
  have hdim : Fintype.card n ≤ Fintype.card (Word s × n) := by
    exact Fintype.card_le_of_injective (fun i => (zeroWord s, i)) (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨T, hT, hTdist⟩ := exists_mask_rank S (Fintype.card n) hdim
  have hST : ‖mask T - mask S‖ ≤ ‖Z - mask S‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hTdist, ← hZtrace, ← mask_trace]
    exact MatrixRound.abs_trace_sub_le_frobenius_sq Z _ hZ (mask_proj S)
  have hZdist : ‖Z - mask T‖ ≤ 4 * δ := by
    calc
      _ ≤ ‖Z - mask S‖ + ‖mask T - mask S‖ := norm_triangle Z (mask T) (mask S)
      _ ≤ _ := by linarith
  obtain ⟨M, hM, hMmask⟩ := exists_inclusion T hT
  obtain ⟨J, hJ, hJrange, hJclose⟩ := exists_aligned_isometry W M hW hM
  rw [hMmask] at hJrange hJclose
  have hcut : mask T * J = J := by
    rw [← hJrange, Matrix.mul_assoc, hJ, Matrix.mul_one]
  let Q (i : Fin s) := Jᵀ * D i * J
  have hprod (i j : Fin s) : Q i * Q j = Jᵀ * (D i * D j) * J := by
    have hmask : mask T * D j = D j * mask T := (diagonals_commute _ _).eq
    have hDj : mask T * (D j * J) = D j * J := by
      rw [← Matrix.mul_assoc, hmask, Matrix.mul_assoc, hcut]
    calc
      _ = Jᵀ * (D i * ((J * Jᵀ) * (D j * J))) := by
        simp only [Q, Matrix.mul_assoc]
      _ = _ := by rw [hJrange, hDj]; simp only [Matrix.mul_assoc]
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, by rw [hprod, (hD i).2]⟩
    simp only [Q, transpose_mul, transpose_transpose, (hD i).1, Matrix.mul_assoc]
  · intro i j
    have hc : D i * D j = D j * D i := (diagonals_commute _ _).eq
    change Q i * Q j = Q j * Q i
    rw [hprod, hprod, hc]
  · intro i
    have hs : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by have := i.isLt; omega)
    have hb : (s : ℝ) * ε ≤ (s : ℝ)^2 * ε := by
      apply mul_le_mul_of_nonneg_right _ hε
      nlinarith [mul_nonneg (show 0 ≤ (s : ℝ) - 1 by linarith) (Nat.cast_nonneg s : 0 ≤ (s : ℝ))]
    have h := compression_error W J hW hJ (D i) (hD i) (P i)
    dsimp only [Q]
    change ‖P i - Jᵀ * D i * J‖ ≤ _
    change ‖W - J‖ ≤ 2 * ‖Z - mask T‖ at hJclose
    linarith [hWerr i, mul_nonneg (sq_nonneg (s : ℝ)) hε]

end Networks.SeedRepair
