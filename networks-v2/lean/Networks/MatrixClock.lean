import Capacity.Edges
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing

/-! Dimension-free estimates for the dyadic matrix clock. All matrix error norms
below are the unnormalized Frobenius norm. -/

noncomputable section

namespace Networks.MatrixClock

open scoped Matrix

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

section OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm, used for the domain constraint on each letter. -/
def opNorm {N : ℕ} (X : Mat N) : ℝ := ‖X‖

def Contraction {N : ℕ} (X : Mat N) : Prop := opNorm X ≤ 1

variable {N : ℕ}

theorem opNorm_nonneg (X : Mat N) : 0 ≤ opNorm X := norm_nonneg _

theorem opNorm_transpose (X : Mat N) : opNorm Xᵀ = opNorm X := by
  simpa only [opNorm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose X

theorem opNorm_mul (X Y : Mat N) : opNorm (X * Y) ≤ opNorm X * opNorm Y :=
  Matrix.l2_opNorm_mul X Y

theorem opNorm_sub (X Y : Mat N) : opNorm (X - Y) ≤ opNorm X + opNorm Y := norm_sub_le _ _

theorem contraction_one : Contraction (1 : Mat N) := by
  change ‖(1 : Mat N)‖ ≤ 1
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)

theorem Contraction.transpose {X : Mat N} (hX : Contraction X) : Contraction Xᵀ := by
  simpa only [Contraction, opNorm_transpose] using hX

theorem Contraction.mul {X Y : Mat N} (hX : Contraction X) (hY : Contraction Y) :
    Contraction (X * Y) :=
  (opNorm_mul X Y).trans ((mul_le_mul_of_nonneg_right hX (opNorm_nonneg Y)).trans
    (by simpa using (show opNorm Y ≤ 1 from hY)))

theorem Contraction.pow {X : Mat N} (hX : Contraction X) (n : ℕ) : Contraction (X ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (contraction_one (N := N))
  | succ n ih => simpa only [pow_succ] using ih.mul hX

theorem contraction_projection {X : Mat N} (hX : Capacity.Edge.IsProjection X) :
    Contraction X := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self X
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hX.1, hX.2] at h
  change ‖X‖ ≤ 1
  nlinarith [norm_nonneg X, sq_nonneg (‖X‖ - 1)]

theorem contraction_complement {X : Mat N} (hX : Capacity.Edge.IsProjection X) :
    Contraction (1 - X) := by
  apply contraction_projection
  constructor
  · simp [hX.1]
  · calc
      (1 - X) * (1 - X) = 1 - X - X + X * X := by noncomm_ring
      _ = 1 - X := by rw [hX.2]; abel

private theorem column_norm_le (X : Mat N) (v : EuclideanSpace ℝ (Fin N)) :
    ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (X *ᵥ v)‖ ≤ opNorm X * ‖v‖ :=
  Matrix.l2_opNorm_mulVec X v

end OperatorNorm

open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

private def column (X : Mat N) (j : Fin N) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => X i j)

private theorem frobenius_sq_cols (X : Mat N) : ‖X‖ ^ 2 = ∑ j, ‖column X j‖ ^ 2 := by
  change ‖WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => X i j))‖ ^ 2 = _
  simp_rw [column, EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_comm

theorem frobenius_mul_left (X Y : Mat N) : ‖X * Y‖ ≤ opNorm X * ‖Y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (opNorm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, frobenius_sq_cols, frobenius_sq_cols, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (opNorm_nonneg _) (norm_nonneg _))).mpr
  exact column_norm_le X (column Y j)

theorem frobenius_mul_right (X Y : Mat N) : ‖X * Y‖ ≤ ‖X‖ * opNorm Y := by
  rw [← Matrix.frobenius_norm_transpose (X * Y), Matrix.transpose_mul]
  simpa only [Matrix.frobenius_norm_transpose, opNorm_transpose, mul_comm] using
    frobenius_mul_left Yᵀ Xᵀ

theorem mul_left_le {X : Mat N} (hX : Contraction X) (Y : Mat N) : ‖X * Y‖ ≤ ‖Y‖ :=
  (frobenius_mul_left _ _).trans (by simpa using mul_le_mul_of_nonneg_right hX (norm_nonneg Y))

theorem mul_right_le {Y : Mat N} (hY : Contraction Y) (X : Mat N) : ‖X * Y‖ ≤ ‖X‖ :=
  (frobenius_mul_right _ _).trans (by simpa using mul_le_mul_of_nonneg_left hY (norm_nonneg X))

/-- The three localization rows, with all errors bounded by the same budget. -/
structure Clock (p H V : Mat N) (ε : ℝ) : Prop where
  hp : Capacity.Edge.IsProjection p
  hH : Contraction H
  hV : Contraction V
  hHt : Hᵀ = H
  root : ‖H * p - p‖ ≤ ε
  shift : ‖H * V - (1 / 2 : ℝ) • (V * H)‖ ≤ ε
  cover : ‖(1 - V * Vᵀ) * (1 - p) * H‖ ≤ ε

def dyadic (l : ℕ) : ℝ := (1 / 2) ^ l

def level (p V : Mat N) (l : ℕ) : Mat N := V ^ l * p * Vᵀ ^ l

def eigDefect (H : Mat N) (l : ℕ) (Z : Mat N) : ℝ := ‖(H - dyadic l • 1) * Z‖

@[simp] theorem dyadic_zero : dyadic 0 = 1 := by simp [dyadic]

theorem dyadic_succ (l : ℕ) : dyadic (l + 1) = (1 / 2) * dyadic l := by
  simp [dyadic, pow_succ, mul_comm]

theorem dyadic_pos (l : ℕ) : 0 < dyadic l := by unfold dyadic; positivity

theorem dyadic_le_one (l : ℕ) : dyadic l ≤ 1 := by
  unfold dyadic
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem dyadic_mul_pow (l : ℕ) : dyadic l * (2 : ℝ) ^ l = 1 := by
  rw [dyadic, ← mul_pow]
  norm_num

@[simp] theorem level_zero (p V : Mat N) : level p V 0 = p := by simp [level]

theorem level_succ (p V : Mat N) (l : ℕ) : level p V (l + 1) = V * level p V l * Vᵀ := by
  simp only [level, pow_succ' V, pow_succ Vᵀ, mul_assoc]

theorem level_contraction {p V : Mat N} (hp : Capacity.Edge.IsProjection p)
    (hV : Contraction V) (l : ℕ) : Contraction (level p V l) :=
  ((hV.pow l).mul (contraction_projection hp)).mul (hV.transpose.pow l)

theorem level_transpose {p V : Mat N} (hp : Capacity.Edge.IsProjection p) (l : ℕ) :
    (level p V l)ᵀ = level p V l := by
  induction l with
  | zero => simpa only [level_zero] using hp.1
  | succ l ih => simp only [level_succ, Matrix.transpose_mul, Matrix.transpose_transpose, ih, mul_assoc]

variable {p H V : Mat N} {ε : ℝ}

private theorem budget_nonneg (C : Clock p H V ε) : 0 ≤ ε := (norm_nonneg _).trans C.root

private theorem transpose_sub (X Y : Mat N) : ‖Xᵀ - Yᵀ‖ = ‖X - Y‖ := by
  rw [← Matrix.transpose_sub, Matrix.frobenius_norm_transpose]

private theorem root_left (C : Clock p H V ε) : ‖p * H - p‖ ≤ ε := by
  simpa only [Matrix.transpose_mul, C.hp.1, C.hHt, transpose_sub] using
    (show ‖(H * p)ᵀ - pᵀ‖ ≤ ε by rw [transpose_sub]; exact C.root)

private theorem back_shift (C : Clock p H V ε) : ‖(2 : ℝ) • (Vᵀ * H) - H * Vᵀ‖ ≤ 2 * ε := by
  have h : ‖Vᵀ * H - (1 / 2 : ℝ) • (H * Vᵀ)‖ ≤ ε := by
    have ht : ‖(H * V)ᵀ - ((1 / 2 : ℝ) • (V * H))ᵀ‖ ≤ ε := by
      rw [transpose_sub]
      exact C.shift
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, C.hHt] using ht
  rw [show (2 : ℝ) • (Vᵀ * H) - H * Vᵀ =
      (2 : ℝ) • (Vᵀ * H - (1 / 2 : ℝ) • (H * Vᵀ)) by
        rw [smul_sub, smul_smul]; norm_num]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

private theorem complement_opNorm (C : Clock p H V ε) : opNorm (1 - V * Vᵀ) ≤ 2 := by
  have h := opNorm_sub 1 (V * Vᵀ)
  have h₁ : Contraction (1 : Mat N) := contraction_one
  have h₂ : Contraction (V * Vᵀ) := C.hV.mul C.hV.transpose
  unfold Contraction at h₁ h₂
  linarith

private theorem cover_level (C : Clock p H V ε) (l : ℕ) {Z : Mat N} (hZ : Contraction Z) :
    ‖(1 - V * Vᵀ) * (1 - p) * Z‖ ≤ (2 : ℝ) ^ l * (ε + 2 * eigDefect H l Z) := by
  let D := (1 : Mat N) - V * Vᵀ
  let d := dyadic l
  let F := (H - d • 1) * Z
  have hDZ : d • (D * (1 - p) * Z) = (D * (1 - p) * H) * Z - D * ((1 - p) * F) := by
    rw [← mul_assoc D (1 - p) F]
    let E := D * (1 - p)
    change d • (E * Z) = E * H * Z - E * F
    dsimp [F]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
    abel
  have h₁ : ‖(D * (1 - p) * H) * Z‖ ≤ ε := (mul_right_le hZ _).trans C.cover
  have h₂ : ‖D * ((1 - p) * F)‖ ≤ 2 * eigDefect H l Z := by
    refine (frobenius_mul_left D _).trans ?_
    exact mul_le_mul (complement_opNorm C) (mul_left_le (contraction_complement C.hp) F)
      (norm_nonneg _) (by norm_num)
  have h₃ := (norm_sub_le ((D * (1 - p) * H) * Z) (D * ((1 - p) * F))).trans (add_le_add h₁ h₂)
  rw [← hDZ, norm_smul, Real.norm_eq_abs, abs_of_pos (dyadic_pos l)] at h₃
  have hd : (2 : ℝ)^l * d = 1 := by simpa [d, mul_comm] using dyadic_mul_pow l
  have result := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2 : ℝ)^l)
  change (2 : ℝ)^l * (d * _) ≤ _ at result
  rw [← mul_assoc, hd, one_mul] at result
  exact result

private theorem back_root (C : Clock p H V ε) {Z : Mat N} (hZ : Contraction Z) :
    ‖Vᵀ * Z‖ ≤ 2 * eigDefect H 0 Z + 2 * ε := by
  have he : (2 : ℝ) • (Vᵀ * Z) = H * (Vᵀ * Z) +
      ((2 : ℝ) • (Vᵀ * H) - H * Vᵀ) * Z - (2 : ℝ) • (Vᵀ * ((H - 1) * Z)) := by
    simp only [sub_mul, mul_sub, smul_sub, one_mul, smul_mul_assoc, mul_assoc]
    abel
  have h₁ := mul_left_le C.hH (Vᵀ * Z)
  have h₂ := (mul_right_le hZ _).trans (back_shift C)
  have h₃ : ‖(2 : ℝ) • (Vᵀ * ((H - 1) * Z))‖ ≤ 2 * eigDefect H 0 Z := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa [eigDefect] using mul_le_mul_of_nonneg_left
      (mul_left_le C.hV.transpose ((H - 1) * Z)) (by norm_num : (0 : ℝ) ≤ 2)
  have h₄ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₄
  linarith

private theorem root_eigDefect (C : Clock p H V ε) : eigDefect H 0 p ≤ ε := by
  simpa [eigDefect, sub_mul] using C.root

private theorem localize_root (C : Clock p H V ε) {Z : Mat N} (hZ : Contraction Z) :
    ‖(1 - p) * Z‖ ≤ 32 * (eigDefect H 0 Z + ε) := by
  let D := (1 : Mat N) - V * Vᵀ
  have he : (1 - p) * Z = D * (1 - p) * Z + V * (Vᵀ * Z - (Vᵀ * p) * Z) := by
    dsimp [D]; noncomm_ring
  rw [he]
  have h₁ := cover_level C 0 hZ
  have h₂ := back_root C hZ
  have h₃ : ‖(Vᵀ * p) * Z‖ ≤ 4 * ε := by
    have hb := back_root C (contraction_projection C.hp)
    have he := root_eigDefect C
    have hz := mul_right_le hZ (Vᵀ * p)
    linarith
  refine (norm_add_le _ _).trans ?_
  have h₄ := (mul_left_le C.hV (Vᵀ * Z - (Vᵀ * p) * Z)).trans (norm_sub_le _ _)
  have hd : 0 ≤ eigDefect H 0 Z := norm_nonneg _
  have hε := budget_nonneg C
  simp only [pow_zero, one_mul] at h₁
  linarith

private theorem p_succ (C : Clock p H V ε) (l : ℕ) {Z : Mat N} (hZ : Contraction Z) :
    ‖p * Z‖ ≤ 2 * (eigDefect H (l + 1) Z + ε) := by
  let d := dyadic (l + 1)
  have he : (1 - d) • (p * Z) = p * ((H - d • 1) * Z) - (p * H - p) * Z := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_smul, one_smul, mul_assoc, one_mul]
    abel
  have h₁ := mul_left_le (contraction_projection C.hp) ((H - d • 1) * Z)
  have h₂ := (mul_right_le hZ (p * H - p)).trans (root_left C)
  have h₃ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  change ‖p * ((H - d • 1) * Z) - (p * H - p) * Z‖ ≤ eigDefect H (l + 1) Z + ε at h₃
  rw [← he, norm_smul, Real.norm_eq_abs] at h₃
  have hd : d ≤ 1 / 2 := by
    dsimp [d]
    rw [dyadic_succ]
    linarith [dyadic_le_one l]
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - d)] at h₃
  have h₄ := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - d by linarith)
    (norm_nonneg (p * Z))
  linarith

private theorem cover_succ (C : Clock p H V ε) (l : ℕ) {Z : Mat N} (hZ : Contraction Z) :
    ‖(1 - V * Vᵀ) * Z‖ ≤ 6 * (2 : ℝ) ^ (l + 1) * (eigDefect H (l + 1) Z + ε) := by
  let D := (1 : Mat N) - V * Vᵀ
  have he : D * Z = D * (1 - p) * Z + D * (p * Z) := by noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  let t := (2 : ℝ) ^ (l + 1)
  let d := eigDefect H (l + 1) Z
  have hd : 0 ≤ d := norm_nonneg _
  have hε := budget_nonneg C
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have h₁ : ‖D * (1 - p) * Z‖ ≤ (2 * t) * (d + ε) := by
    refine (cover_level C (l + 1) hZ).trans ?_
    change t * (ε + 2 * d) ≤ (2 * t) * (d + ε)
    rw [show (2 * t) * (d + ε) = t * (2 * (d + ε)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one ht)
  have h₂ : ‖D * (p * Z)‖ ≤ 4 * (d + ε) := by
    refine (frobenius_mul_left D _).trans ?_
    calc
      opNorm D * ‖p * Z‖ ≤ 2 * (2 * (d + ε)) :=
        mul_le_mul (complement_opNorm C) (p_succ C l hZ) (norm_nonneg _) (by norm_num)
      _ = 4 * (d + ε) := by ring
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hd hε)

private theorem back_defect (C : Clock p H V ε) (l : ℕ) {Z : Mat N} (hZ : Contraction Z) :
    eigDefect H l (Vᵀ * Z) ≤ 2 * eigDefect H (l + 1) Z + 2 * ε := by
  have he : (H - dyadic l • 1) * (Vᵀ * Z) =
      (2 : ℝ) • (Vᵀ * ((H - dyadic (l + 1) • 1) * Z)) -
      ((2 : ℝ) • (Vᵀ * H) - H * Vᵀ) * Z := by
    rw [dyadic_succ]
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      smul_smul, mul_assoc]
    rw [show (2 : ℝ) * (1 / 2 * dyadic l) = dyadic l by ring]
    abel
  unfold eigDefect
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((mul_right_le hZ _).trans (back_shift C)))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (mul_left_le C.hV.transpose _) (by norm_num)

/-- The clock level contains every approximate eigenvector at its dyadic frequency,
with exponential loss independent of ambient dimension. -/
theorem localize (C : Clock p H V ε) (l : ℕ) (Z : Mat N) (hZ : Contraction Z) :
    ‖(1 - level p V l) * Z‖ ≤ (32 : ℝ) ^ (l + 1) * (eigDefect H l Z + ε) := by
  induction l generalizing Z with
  | zero => simpa using localize_root C hZ
  | succ l ih =>
    rw [show (1 - level p V (l + 1)) * Z =
        (1 - V * Vᵀ) * Z + V * ((1 - level p V l) * (Vᵀ * Z)) by
          rw [level_succ]; noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    let t := (32 : ℝ) ^ (l + 1)
    let d := eigDefect H (l + 1) Z
    have hd : 0 ≤ d := norm_nonneg _
    have hε := budget_nonneg C
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht₂ : (2 : ℝ) ^ (l + 1) ≤ t := by
      dsimp [t]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h₁ := cover_succ C l hZ
    have h₂ := (mul_left_le C.hV _).trans (ih _ (C.hV.transpose.mul hZ))
    have h₃ := back_defect C l hZ
    have h₄ : ‖V * ((1 - level p V l) * (Vᵀ * Z))‖ ≤ t * (3 * (d + ε)) :=
      h₂.trans (mul_le_mul_of_nonneg_left (by change eigDefect H l (Vᵀ * Z) + ε ≤ _; linarith) ht)
    have h₅ : ‖(1 - V * Vᵀ) * Z‖ ≤ 6 * t * (d + ε) :=
      h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ (by norm_num)) (add_nonneg hd hε))
    refine (add_le_add h₅ h₄).trans ?_
    rw [pow_succ]
    change 6 * t * (d + ε) + t * (3 * (d + ε)) ≤ t * 32 * (d + ε)
    calc
      _ = (9 * t) * (d + ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hd hε)

private theorem frobenius_sq_entries (X : Mat N) : ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  change ‖WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => X i j))‖ ^ 2 = _
  simp_rw [PiLp.norm_sq_eq_of_L2]

/-- Compare two diagonal intertwining residuals using a scalar bound on their coefficients. -/
theorem diagonal_intertwine_le (X : Mat N) (a b f g : Fin N → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (h : ∀ i j, |f i - g j| ≤ C * |a i - b j|) :
    ‖Matrix.diagonal f * X - X * Matrix.diagonal g‖ ≤
      C * ‖Matrix.diagonal a * X - X * Matrix.diagonal b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow, frobenius_sq_entries, frobenius_sq_entries, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_comm (X i j) (g j), mul_comm (X i j) (b j), ← sub_mul, ← sub_mul]
  simp only [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)).trans_eq (mul_assoc _ _ _)

/-- A Lipschitz scalar functional calculus contracts a diagonal intertwining residual. -/
theorem diagonal_lipschitz_intertwine (X : Mat N) (a b : Fin N → ℝ) (f : ℝ → ℝ)
    (h : ∀ x y, |f x - f y| ≤ |x - y|) :
    ‖Matrix.diagonal (f ∘ a) * X - X * Matrix.diagonal (f ∘ b)‖ ≤
      ‖Matrix.diagonal a * X - X * Matrix.diagonal b‖ := by
  simpa only [one_mul] using diagonal_intertwine_le X a b (f ∘ a) (f ∘ b) 1 zero_le_one
    (fun i j => by simpa only [Function.comp_apply, one_mul] using h (a i) (b j))

/-- The diagonal projection on the given scalar level in diagonal coordinates. -/
def spectralIndicator (a : Fin N → ℝ) (t : ℝ) : Mat N :=
  Matrix.diagonal fun i => if a i = t then 1 else 0

theorem spectralIndicator_projection (a : Fin N → ℝ) (t : ℝ) :
    Capacity.Edge.IsProjection (spectralIndicator a t) := by
  refine ⟨Matrix.diagonal_transpose _, ?_⟩
  rw [spectralIndicator, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

/-- Intertwining an isolated level only uses the gap on entries which leave that level. -/
theorem spectralIndicator_intertwine (X : Mat N) (a b : Fin N → ℝ) (t γ : ℝ)
    (hγ : 0 < γ) (hgap : ∀ i j, (a i = t ↔ b j = t) ∨ γ ≤ |a i - b j|) :
    ‖spectralIndicator a t * X - X * spectralIndicator b t‖ ≤
      γ⁻¹ * ‖Matrix.diagonal a * X - X * Matrix.diagonal b‖ := by
  unfold spectralIndicator
  apply diagonal_intertwine_le X a b _ _ _ (inv_nonneg.mpr hγ.le)
  intro i j
  have hscale {x : ℝ} (hx : γ ≤ x) : 1 ≤ γ⁻¹ * x := by
    rw [← inv_mul_cancel₀ hγ.ne']
    exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hγ.le)
  by_cases ha : a i = t <;> by_cases hb : b j = t
  · simp [ha, hb]
  · simpa [ha, hb] using hscale ((hgap i j).resolve_left (fun h => hb (h.mp ha)))
  · simpa [ha, hb] using hscale ((hgap i j).resolve_left (fun h => ha (h.mpr hb)))
  · simpa [ha, hb] using mul_nonneg (inv_nonneg.mpr hγ.le) (abs_nonneg (a i - b j))

private theorem dyadic_drop {k l : ℕ} (h : k < l) : dyadic l ≤ dyadic k / 2 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [hm, dyadic, pow_add, ← dyadic, dyadic_succ, ← dyadic]
  have hp := dyadic_pos k
  have hm := dyadic_le_one m
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)

/-- The positive dyadic clock values are isolated even after adjoining zero and two. -/
theorem dyadic_gap (l : ℕ) {x : ℝ}
    (hx : x = 0 ∨ x = 2 ∨ ∃ k, x = dyadic k) (hne : x ≠ dyadic l) :
    dyadic l / 2 ≤ |x - dyadic l| := by
  have hp := dyadic_pos l
  have h₁ := dyadic_le_one l
  rcases hx with rfl | rfl | ⟨k, rfl⟩
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rcases lt_or_gt_of_ne (show k ≠ l by rintro rfl; exact hne rfl) with hkl | hlk
    · have h := dyadic_drop hkl
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h := dyadic_drop hlk
      rw [abs_of_nonpos (by linarith)]
      linarith

/-- Entrywise localization for two already rounded diagonal clocks. Allowing `2` in
both spectra permits the right clock to be twice another rounded clock. -/
theorem dyadic_intertwine (X : Mat N) (a b : Fin N → ℝ) (l : ℕ)
    (ha : ∀ i, a i = 0 ∨ a i = 2 ∨ ∃ k, a i = dyadic k)
    (hb : ∀ j, b j = 0 ∨ b j = 2 ∨ ∃ k, b j = dyadic k) :
    ‖spectralIndicator a (dyadic l) * X - X * spectralIndicator b (dyadic l)‖ ≤
      (2 : ℝ) ^ (l + 1) * ‖Matrix.diagonal a * X - X * Matrix.diagonal b‖ := by
  have hpos : 0 < dyadic l / 2 := by positivity [dyadic_pos l]
  have hpow : (dyadic l / 2)⁻¹ = (2 : ℝ) ^ (l + 1) := by
    apply (inv_eq_of_mul_eq_one_right ?_)
    rw [pow_succ]
    calc
      dyadic l / 2 * (2 ^ l * 2) = dyadic l * 2 ^ l := by ring
      _ = 1 := dyadic_mul_pow l
  rw [← hpow]
  apply spectralIndicator_intertwine X a b _ _ hpos
  intro i j
  by_cases h₁ : a i = dyadic l <;> by_cases h₂ : b j = dyadic l
  · left; simp [h₁, h₂]
  · right
    rw [h₁, abs_sub_comm]
    exact dyadic_gap l (hb j) h₂
  · right
    rw [h₂]
    exact dyadic_gap l (ha i) h₁
  · left; simp [h₁, h₂]

#print axioms localize
#print axioms diagonal_lipschitz_intertwine
#print axioms dyadic_intertwine

end Networks.MatrixClock
