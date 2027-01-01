import Networks.MatrixSweep

/-! Algebra and norm bounds for translation by the orthogonal clock shift. -/

noncomputable section

namespace Networks.MatrixSweep

open Networks.MatrixClock
open scoped Matrix

variable {N : ℕ} {U : Mat N}

theorem shift_mul (hu : Uᵀ * U = 1) (X Y : Mat N) (t : ℕ) :
    shift U (X * Y) t = shift U X t * shift U Y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [shift, ih]
    let A := shift U X t
    let B := shift U Y t
    change Uᵀ * (A * B) * U = (Uᵀ * A * U) * (Uᵀ * B * U)
    have hv : U * Uᵀ = 1 := mul_eq_one_comm.mp hu
    calc
      Uᵀ * (A * B) * U = Uᵀ * A * (U * Uᵀ) * B * U := by
        rw [hv, mul_one, mul_assoc Uᵀ A B]
      _ = _ := by noncomm_ring

theorem shift_sub (_hu : Uᵀ * U = 1) (X Y : Mat N) (t : ℕ) :
    shift U (X - Y) t = shift U X t - shift U Y t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [shift, ih, mul_sub, sub_mul]

theorem shift_add (_hu : Uᵀ * U = 1) (X Y : Mat N) (t : ℕ) :
    shift U (X + Y) t = shift U X t + shift U Y t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [shift, ih, mul_add, add_mul]

theorem shift_one (hu : Uᵀ * U = 1) (t : ℕ) : shift U 1 t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [shift, ih, mul_one, hu]

theorem shift_zero (_hu : Uᵀ * U = 1) (t : ℕ) : shift U 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [shift, ih, mul_zero, zero_mul]

theorem shift_smul (_hu : Uᵀ * U = 1) (a : ℝ) (X : Mat N) (t : ℕ) :
    shift U (a • X) t = a • shift U X t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [shift, ih, mul_smul_comm, smul_mul_assoc]

theorem shift_next (_hu : Uᵀ * U = 1) (X : Mat N) (t : ℕ) :
    shift U (Uᵀ * X * U) t = shift U X (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Uᵀ * shift U (Uᵀ * X * U) t * U = Uᵀ * shift U X (t + 1) * U
    rw [ih]

open scoped Matrix.Norms.L2Operator in
private theorem contraction_of_orthogonal (hu : Uᵀ * U = 1) : Contraction U := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hu] at h
  have h₁ : ‖(1 : Mat N)‖ ≤ 1 := contraction_one
  change ‖U‖ ≤ 1
  nlinarith [norm_nonneg U]

open scoped Matrix.Norms.Frobenius

theorem shift_norm_le (hu : Uᵀ * U = 1) (X : Mat N) (t : ℕ) :
    ‖shift U X t‖ ≤ ‖X‖ := by
  have hU := contraction_of_orthogonal hu
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    exact (mul_right_le hU _).trans ((mul_left_le hU.transpose _).trans ih)

theorem shift_residual (hu : Uᵀ * U = 1) (t : ℕ) {X : Mat N} {e : ℝ} (h : ‖X‖ ≤ e) :
    ‖shift U X t‖ ≤ e :=
  (shift_norm_le hu X t).trans h

theorem shift_projection (hu : Uᵀ * U = 1) {X : Mat N}
    (hx : Capacity.Edge.IsProjection X) (t : ℕ) :
    Capacity.Edge.IsProjection (shift U X t) := by
  constructor
  · induction t with
    | zero => exact hx.1
    | succ t ih =>
      simp only [shift, Matrix.transpose_mul, Matrix.transpose_transpose, ih, mul_assoc]
  · rw [← shift_mul hu, hx.2]

theorem shift_psd (_hu : Uᵀ * U = 1) {X : Mat N} (hx : X.PosSemidef) (t : ℕ) :
    (shift U X t).PosSemidef := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    simpa only [shift, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ih.conjTranspose_mul_mul_same U

end Networks.MatrixSweep

#print axioms Networks.MatrixSweep.shift_mul
#print axioms Networks.MatrixSweep.shift_projection
#print axioms Networks.MatrixSweep.shift_psd
#print axioms Networks.MatrixSweep.shift_residual
