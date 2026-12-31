import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! Normalized trace identities for the complement ties and signed edges in §3. -/

namespace Capacity.Edge

open Matrix

variable {ι : Type*} [Fintype ι]

/-- An orthogonal projection on a finite-dimensional real coordinate space. -/
def IsProjection (P : Matrix ι ι ℝ) : Prop := Pᵀ = P ∧ P * P = P

/-- The trace per coordinate. -/
noncomputable def tau (A : Matrix ι ι ℝ) : ℝ := A.trace / (Fintype.card ι : ℝ)

/-- The squared normalized Frobenius norm. -/
noncomputable def sqNorm (A : Matrix ι ι ℝ) : ℝ := tau (Aᵀ * A)

/-- The squared edge term for a coupling matrix. -/
noncomputable def edgeSq (P b Q : Matrix ι ι ℝ) : ℝ := sqNorm (P * b - b * Q)

private theorem tau_add (A B : Matrix ι ι ℝ) : tau (A + B) = tau A + tau B := by
  simp only [tau, trace_add]
  ring

private theorem tau_sub (A B : Matrix ι ι ℝ) : tau (A - B) = tau A - tau B := by
  simp only [tau, trace_sub]
  ring

private theorem tau_smul (c : ℝ) (A : Matrix ι ι ℝ) : tau (c • A) = c * tau A := by
  simp only [tau, trace_smul, smul_eq_mul]
  ring

private theorem tau_transpose (A : Matrix ι ι ℝ) : tau Aᵀ = tau A := by
  simp only [tau, trace_transpose]

private theorem tau_mul_comm (A B : Matrix ι ι ℝ) : tau (A * B) = tau (B * A) := by
  simp only [tau, trace_mul_comm A B]

private theorem tau_one [DecidableEq ι] [Nonempty ι] : tau (1 : Matrix ι ι ℝ) = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [tau, trace_one, div_self hcard]

private theorem sqNorm_sub (A B : Matrix ι ι ℝ) :
    sqNorm (A - B) = sqNorm A + sqNorm B - 2 * tau (Aᵀ * B) := by
  have hcross : tau (Bᵀ * A) = tau (Aᵀ * B) := by
    rw [← tau_transpose (Bᵀ * A), transpose_mul, transpose_transpose]
  simp only [sqNorm, transpose_sub, sub_mul, mul_sub, tau_sub, hcross]
  ring

private theorem sqNorm_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    sqNorm (c • A) = c ^ 2 * sqNorm A := by
  simp only [sqNorm, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, tau_smul]
  ring

private theorem sqNorm_neg (A : Matrix ι ι ℝ) : sqNorm (-A) = sqNorm A := by
  simp [sqNorm]

variable [DecidableEq ι]

/-- The squared distance of two projections and their complement error sum to one. -/
theorem tie_sq [Nonempty ι] (X Y : Matrix ι ι ℝ) (hX : IsProjection X)
    (hY : IsProjection Y) : sqNorm (X - Y) = 1 - sqNorm (X + Y - 1) := by
  have hdiff : (X - Y)ᵀ * (X - Y) = X + Y - X * Y - Y * X := by
    rw [transpose_sub, hX.1, hY.1]
    calc
      (X - Y) * (X - Y) = X * X + Y * Y - X * Y - Y * X := by noncomm_ring
      _ = _ := by rw [hX.2, hY.2]
  have hsum : (X + Y - 1)ᵀ * (X + Y - 1) = 1 - X - Y + X * Y + Y * X := by
    rw [transpose_sub, transpose_add, transpose_one, hX.1, hY.1]
    calc
      (X + Y - 1) * (X + Y - 1) =
          1 - X - Y + X * Y + Y * X + (X * X - X) + (Y * Y - Y) := by noncomm_ring
      _ = _ := by simp [hX.2, hY.2]
  simp only [sqNorm, hdiff, hsum, tau_add, tau_sub, tau_one]
  ring

/-- The coupling `b = -μ I` penalizes deviation from complementary projections. -/
theorem tie_edge [Nonempty ι] (X Y : Matrix ι ι ℝ) (hX : IsProjection X)
    (hY : IsProjection Y) (μ : ℝ) :
    edgeSq X ((-μ) • 1) Y = μ ^ 2 * (1 - sqNorm (X + Y - 1)) := by
  simp only [edgeSq, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, ← smul_sub,
    sqNorm_smul, neg_sq, tie_sq X Y hX hY]

omit [DecidableEq ι] in
/-- Expansion of the edge with `b = -M` on arbitrary projections. -/
theorem edge_expand (P M Z : Matrix ι ι ℝ) (hP : IsProjection P) (hZ : IsProjection Z) :
    edgeSq P (-M) Z =
      tau (P * M * Mᵀ) + tau (Z * Mᵀ * M) - 2 * tau (P * M * Z * Mᵀ) := by
  have hleft : sqNorm (P * M) = tau (P * M * Mᵀ) := by
    rw [sqNorm, transpose_mul, hP.1]
    calc
      tau ((Mᵀ * P) * (P * M)) = tau (Mᵀ * ((P * P) * M)) := by simp only [mul_assoc]
      _ = _ := by rw [hP.2, tau_mul_comm Mᵀ]
  have hright : sqNorm (M * Z) = tau (Z * Mᵀ * M) := by
    rw [sqNorm, transpose_mul, hZ.1]
    calc
      tau ((Z * Mᵀ) * (M * Z)) = tau ((Z * Mᵀ * M) * Z) := by simp only [mul_assoc]
      _ = tau (Z * (Z * Mᵀ * M)) := tau_mul_comm _ _
      _ = tau ((Z * Z) * Mᵀ * M) := by simp only [mul_assoc]
      _ = _ := by rw [hZ.2]
  have hcross : tau ((P * M)ᵀ * (M * Z)) = tau (P * M * Z * Mᵀ) := by
    rw [transpose_mul, hP.1]
    calc
      tau ((Mᵀ * P) * (M * Z)) = tau (Mᵀ * (P * M * Z)) := by simp only [mul_assoc]
      _ = _ := tau_mul_comm _ _
  have hneg : P * (-M) - (-M) * Z = -(P * M - M * Z) := by
    noncomm_ring
  rw [edgeSq, hneg, sqNorm_neg, sqNorm_sub, hleft, hright, hcross]

omit [DecidableEq ι] in
/-- The field corrections cancel the field at the second endpoint. -/
theorem corrected_edge (P M Z : Matrix ι ι ℝ) (hP : IsProjection P) (hZ : IsProjection Z)
    (ε : ℝ) :
    edgeSq P (-M) Z + ε * tau (P * M * Mᵀ) - tau (Z * Mᵀ * M) =
      (1 + ε) * tau (P * M * Mᵀ) - 2 * tau (P * M * Z * Mᵀ) := by
  rw [edge_expand P M Z hP hZ]
  ring

omit [DecidableEq ι] in
/-- Using the copy of the projection gives the negative coefficient. -/
theorem negative_edge (P M : Matrix ι ι ℝ) (hP : IsProjection P) :
    edgeSq P (-M) P - tau (P * M * Mᵀ) - tau (P * Mᵀ * M) =
      -2 * tau (P * M * P * Mᵀ) := by
  rw [edge_expand P M P hP hP]
  ring

/-- The complement of an orthogonal projection is an orthogonal projection. -/
theorem complement_projection (P : Matrix ι ι ℝ) (hP : IsProjection P) :
    IsProjection (1 - P) := by
  constructor
  · rw [transpose_sub, transpose_one, hP.1]
  · calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = _ := by rw [hP.2, sub_add_cancel]

/-- Using the complementary copy gives the positive coefficient. -/
theorem positive_edge (P M : Matrix ι ι ℝ) (hP : IsProjection P) :
    edgeSq P (-M) (1 - P) + tau (P * M * Mᵀ) - tau ((1 - P) * Mᵀ * M) =
      2 * tau (P * M * P * Mᵀ) := by
  have hcross : tau (P * M * (1 - P) * Mᵀ) =
      tau (P * M * Mᵀ) - tau (P * M * P * Mᵀ) := by
    simp only [mul_sub, sub_mul, mul_one, tau_sub]
  rw [edge_expand P M (1 - P) hP (complement_projection P hP), hcross]
  ring

/-- The sum of the two tangent blocks has the same squared norm as the edge. -/
theorem tangent_edge_sq (P b Q : Matrix ι ι ℝ) (hP : IsProjection P) :
    sqNorm (P * b * (1 - Q) + (1 - P) * b * Q) = edgeSq P b Q := by
  let L := P * b * (1 - Q)
  let R := (1 - P) * b * Q
  have hdiff : L - R = P * b - b * Q := by
    dsimp [L, R]
    noncomm_ring
  have horth : Lᵀ * R = 0 := by
    dsimp [L, R]
    simp only [transpose_mul, hP.1]
    calc
      ((1 - Q)ᵀ * (bᵀ * P)) * ((1 - P) * b * Q) =
          (1 - Q)ᵀ * bᵀ * (P * (1 - P)) * b * Q := by simp only [mul_assoc]
      _ = _ := by simp [mul_sub, hP.2]
  have hzero : tau (0 : Matrix ι ι ℝ) = 0 := by
    simp [tau]
  change sqNorm (L + R) = sqNorm (P * b - b * Q)
  rw [← hdiff, ← sub_neg_eq_add, sqNorm_sub L (-R), sqNorm_sub L R,
    sqNorm_neg, mul_neg, horth, neg_zero, hzero]

end Capacity.Edge
