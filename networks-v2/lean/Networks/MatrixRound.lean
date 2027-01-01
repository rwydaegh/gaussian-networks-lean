import Capacity.Edges
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Module
import Networks.Gram

/-! Spectral rounding with unnormalized trace and Frobenius norm. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix

namespace Networks.MatrixRound

variable {n : Type*} [Fintype n] [DecidableEq n]

private def roundValue (x : ℝ) : ℝ := if 1 / 2 < x then 1 else 0

private theorem roundValue_mul_self (x : ℝ) :
    roundValue x * roundValue x = roundValue x := by
  unfold roundValue
  split <;> norm_num

private theorem roundValue_error (x : ℝ) :
    |x - roundValue x| ≤ 2 * |x - x * x| := by
  have hfactor : x - x * x = x * (1 - x) := by ring
  rw [hfactor, abs_mul]
  by_cases hx : 1 / 2 < x
  · rw [roundValue, ite_eq_left hx, abs_sub_comm x 1, ← mul_assoc]
    have h : 1 ≤ 2 * |x| := by linarith [le_abs_self x]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg (1 - x))
  · rw [roundValue, ite_eq_right hx, sub_zero, mul_left_comm]
    have h : 1 ≤ 2 * |1 - x| := by linarith [le_abs_self (1 - x)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (abs_nonneg x)

private theorem roundValue_positive_error (x : ℝ) (hx : 0 ≤ x - x * x) :
    |x - roundValue x| ≤ 2 * (x - x * x) ∧ (x - roundValue x) ^ 2 ≤ x - x * x := by
  have hp : 0 ≤ x * (1 - x) := by linarith
  have h01 : 0 ≤ x ∧ 0 ≤ 1 - x := by
    rcases mul_nonneg_iff.mp hp with h | h
    · exact h
    · exfalso
      linarith [h.1, h.2]
  refine ⟨by simpa only [abs_of_nonneg hx] using roundValue_error x, ?_⟩
  by_cases h : 1 / 2 < x
  · rw [roundValue, ite_eq_left h]
    nlinarith only [mul_nonneg h01.2 (show 0 ≤ 2 * x - 1 by linarith)]
  · rw [roundValue, ite_eq_right h, sub_zero]
    nlinarith only [mul_nonneg h01.1 (show 0 ≤ 1 - 2 * x by linarith)]

/-- Round a symmetric matrix at eigenvalue threshold 1/2. If the matrix is
supported on a projection, the rounded projection is supported there too.
A positive semidefinite idempotency defect also controls the trace error. -/
theorem exists_supported_projection_rounding (Y P : Matrix n n ℝ)
    (hY : Y.IsHermitian) (hP : Capacity.Edge.IsProjection P) (hPY : P * Y = Y) :
    ∃ B, Capacity.Edge.IsProjection B ∧ P * B = B ∧ B * P = B ∧
      ‖Y - B‖ ≤ 2 * ‖Y - Y * Y‖ ∧
      ((Y - Y * Y).PosSemidef →
        |Y.trace - B.trace| ≤ 2 * (Y - Y * Y).trace ∧
          ‖Y - B‖ ^ 2 ≤ (Y - Y * Y).trace) := by
  let U := hY.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U
  let s := hY.eigenvalues
  let b := fun i => roundValue (s i)
  let B := F (diagonal b)
  have hYeq : Y = F (diagonal s) := hY.spectral_theorem
  have htrace (M : Matrix n n ℝ) : (F M).trace = M.trace := by
    simp only [F, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul]
  have hherm (d : n → ℝ) : (F (diagonal d))ᴴ = F (diagonal d) := by
    rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose,
      (isHermitian_diagonal d).eq]
  have hsq (d : n → ℝ) : ‖F (diagonal d)‖ ^ 2 = ∑ i, (d i) ^ 2 := by
    rw [Gram.frobenius_sq_eq_trace, hherm, ← map_mul, diagonal_mul_diagonal,
      htrace, trace_diagonal]
    simp only [pow_two]
  have hB : Capacity.Edge.IsProjection B := by
    refine ⟨?_, ?_⟩
    · rw [← conjTranspose_eq_transpose_of_trivial]
      exact hherm b
    · change F (diagonal b) * F (diagonal b) = F (diagonal b)
      rw [← map_mul, diagonal_mul_diagonal]
      congr 2
      exact funext fun i => roundValue_mul_self (s i)
  let c : n → ℝ := fun i => if 1 / 2 < s i then (s i)⁻¹ else 0
  have hfactor : Y * F (diagonal c) = B := by
    rw [hYeq, ← map_mul, diagonal_mul_diagonal]
    change F (diagonal (fun i => s i * c i)) = F (diagonal b)
    congr 2
    funext i
    by_cases hi : 1 / 2 < s i
    · have hne : s i ≠ 0 := by linarith
      simp only [c, b, roundValue, ite_eq_left hi, mul_inv_cancel₀ hne]
    · simp only [c, b, roundValue, ite_eq_right hi, mul_zero]
  have hPB : P * B = B := by
    rw [← hfactor, ← Matrix.mul_assoc, hPY]
  have hBP : B * P = B := by
    simpa only [transpose_mul, hB.1, hP.1] using congrArg Matrix.transpose hPB
  have herr : Y - B = F (diagonal (fun i => s i - b i)) := by
    rw [← diagonal_sub, map_sub, ← hYeq]
  have hdefect : Y - Y * Y = F (diagonal (fun i => s i - s i * s i)) := by
    rw [hYeq, ← map_mul, diagonal_mul_diagonal, ← map_sub, diagonal_sub]
  have hroundsq : ‖Y - B‖ ^ 2 = ∑ i, (s i - b i) ^ 2 := by
    rw [herr, hsq]
  have hdefectsq : ‖Y - Y * Y‖ ^ 2 = ∑ i, (s i - s i * s i) ^ 2 := by
    rw [hdefect, hsq]
  refine ⟨B, hB, hPB, hBP, ?_, ?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
    rw [mul_pow, hroundsq, hdefectsq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := (sq_le_sq₀ (abs_nonneg (s i - b i))
      (mul_nonneg (by norm_num) (abs_nonneg (s i - s i * s i)))).mpr
      (roundValue_error (s i))
    simpa only [sq_abs, mul_pow] using hi
  · intro hdef
    have hdiag : (diagonal (fun i => s i - s i * s i)).PosSemidef := by
      have h := hdef.conjTranspose_mul_mul_same (U : Matrix n n ℝ)
      have hd : F.symm (Y - Y * Y) = diagonal (fun i => s i - s i * s i) := by
        rw [hdefect, F.symm_apply_apply]
      rw [← hd]
      simpa only [F, Unitary.conjStarAlgAut_symm_apply, star_eq_conjTranspose] using h
    have hpoint (i : n) := roundValue_positive_error (s i) (posSemidef_diagonal_iff.mp hdiag i)
    have hdeftrace : (Y - Y * Y).trace = ∑ i, (s i - s i * s i) := by
      rw [hdefect, htrace, trace_diagonal]
    constructor
    · rw [← trace_sub, herr, htrace, trace_diagonal, hdeftrace, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hpoint i).1)
    · rw [hroundsq, hdeftrace]
      exact Finset.sum_le_sum fun i _ => (hpoint i).2

/-- A symmetric matrix has a nearby orthogonal projection with Frobenius error
at most twice its idempotency defect. -/
theorem exists_near_projection (Y : Matrix n n ℝ) (hY : Y.IsHermitian) :
    ∃ B, Capacity.Edge.IsProjection B ∧ ‖B - Y‖ ≤ 2 * ‖Y - Y * Y‖ := by
  have hOne : Capacity.Edge.IsProjection (1 : Matrix n n ℝ) := ⟨transpose_one, one_mul _⟩
  obtain ⟨B, hB, -, -, herr, -⟩ :=
    exists_supported_projection_rounding Y 1 hY hOne (one_mul _)
  exact ⟨B, hB, by simpa only [norm_sub_rev B Y] using herr⟩

/-- A contraction in a projection corner can be rounded within that corner.
The bound uses its idempotency and symmetry defects. -/
theorem exists_supported_rounding_of_contraction (Y P : Matrix n n ℝ)
    (hP : Capacity.Edge.IsProjection P) (hPY : P * Y = Y) (hYP : Y * P = Y)
    (hYleft : (1 - Yᴴ * Y).PosSemidef) (hYright : (1 - Y * Yᴴ).PosSemidef) :
    ∃ B, Capacity.Edge.IsProjection B ∧ P * B = B ∧ B * P = B ∧
      ‖B - Y‖ ≤ 2 * ‖Y - Y * Y‖ + (3 / 2) * ‖Y - Yᴴ‖ := by
  let H : Matrix n n ℝ := (1 / 2 : ℝ) • (Y + Yᴴ)
  let A := Y - Yᴴ
  have hH : H.IsHermitian := by
    change Hᴴ = H
    simp [H, add_comm]
  have hPadj : P * Yᴴ = Yᴴ := by
    have hPh : Pᴴ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.1
    simpa only [conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hYP
  have hPH : P * H = H := by
    simp only [H, mul_smul_comm, mul_add, hPY, hPadj]
  have hmid (M : Matrix n n ℝ) : ‖(1 / 2 : ℝ) • (M + Mᴴ)‖ ≤ ‖M‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (1 / 2 : ℝ) * (‖M‖ + ‖Mᴴ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = _ := by rw [frobenius_norm_conjTranspose]; ring
  have hHY : ‖H - Y‖ = (1 / 2 : ℝ) * ‖A‖ := by
    have he : H - Y = (1 / 2 : ℝ) • (Yᴴ - Y) := by
      dsimp only [H]
      module
    rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      norm_sub_rev]
  have hdefect : H - H * H =
      (1 / 2 : ℝ) • ((Y - Y * Y) + (Y - Y * Y)ᴴ) + (1 / 4 : ℝ) • (A * A) := by
    simp only [H, A, conjTranspose_sub, conjTranspose_mul, smul_mul_assoc, mul_smul_comm,
      add_mul, mul_add, sub_mul, mul_sub]
    module
  have hAA : ‖A * A‖ ≤ 2 * ‖A‖ := by
    have hAdj : (1 - (Yᴴ)ᴴ * Yᴴ).PosSemidef := by
      simpa only [conjTranspose_conjTranspose] using hYright
    calc
      ‖A * A‖ = ‖Y * A - Yᴴ * A‖ := by rw [show A * A = Y * A - Yᴴ * A from sub_mul _ _ _]
      _ ≤ ‖Y * A‖ + ‖Yᴴ * A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ + ‖A‖ := add_le_add (Gram.frobenius_mul_left_le _ _ hYleft)
        (Gram.frobenius_mul_left_le _ _ hAdj)
      _ = 2 * ‖A‖ := by ring
  have hd : ‖H - H * H‖ ≤ ‖Y - Y * Y‖ + (1 / 2) * ‖A‖ := by
    rw [hdefect]
    refine (norm_add_le _ _).trans (add_le_add (hmid _) ?_)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith
  obtain ⟨B, hB, hPB, hBP, hround, -⟩ :=
    exists_supported_projection_rounding H P hH hP hPH
  refine ⟨B, hB, hPB, hBP, ?_⟩
  rw [norm_sub_rev] at hround
  calc
    ‖B - Y‖ ≤ ‖B - H‖ + ‖H - Y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

/-- A contraction with small symmetry and idempotency defects has a nearby
orthogonal projection. -/
theorem exists_rounding_of_contraction (Y : Matrix n n ℝ)
    (hYleft : (1 - Yᴴ * Y).PosSemidef) (hYright : (1 - Y * Yᴴ).PosSemidef) :
    ∃ B, Capacity.Edge.IsProjection B ∧
      ‖B - Y‖ ≤ 2 * ‖Y - Y * Y‖ + (3 / 2) * ‖Y - Yᴴ‖ := by
  have hOne : Capacity.Edge.IsProjection (1 : Matrix n n ℝ) := ⟨transpose_one, one_mul _⟩
  obtain ⟨B, hB, -, -, herr⟩ :=
    exists_supported_rounding_of_contraction Y 1 hOne (one_mul _) (mul_one _) hYleft hYright
  exact ⟨B, hB, herr⟩

private theorem compression_defect (P D : Matrix n n ℝ)
    (hP : Capacity.Edge.IsProjection P) (hD : Capacity.Edge.IsProjection D) :
    P * D * P - (P * D * P) * (P * D * P) =
      ((1 - P) * D * P)ᴴ * ((1 - P) * D * P) := by
  have hCP := Capacity.Edge.complement_projection P hP
  rw [conjTranspose_eq_transpose_of_trivial]
  simp only [transpose_mul, hCP.1, hD.1, hP.1]
  symm
  calc
    _ = P * D * ((1 - P) * (1 - P)) * D * P := by simp only [Matrix.mul_assoc]
    _ = P * D * (1 - P) * D * P := by rw [hCP.2]
    _ = P * (D * D) * P - P * D * (P * P) * D * P := by
      rw [hP.2]
      simp only [mul_sub, sub_mul, mul_one, Matrix.mul_assoc]
    _ = P * D * P - (P * D * P) * (P * D * P) := by
      rw [hD.2]
      simp only [Matrix.mul_assoc]

/-- The rounded compression stays in the corner. Its squared Frobenius error
is bounded by the squared off-corner error, and its trace error by twice that
quantity. -/
theorem exists_compression_projection_sq (P D : Matrix n n ℝ)
    (hP : Capacity.Edge.IsProjection P) (hD : Capacity.Edge.IsProjection D) :
    ∃ B, Capacity.Edge.IsProjection B ∧ P * B = B ∧ B * P = B ∧
      |(P * D * P).trace - B.trace| ≤ 2 * ‖(1 - P) * D * P‖ ^ 2 ∧
      ‖P * D * P - B‖ ^ 2 ≤ ‖(1 - P) * D * P‖ ^ 2 := by
  let Y := P * D * P
  have hY : Y.IsHermitian := by
    change Yᴴ = Y
    simp only [Y, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      hP.1, hD.1, Matrix.mul_assoc]
  have hPY : P * Y = Y := by
    simp only [Y, ← Matrix.mul_assoc, hP.2]
  have hd := compression_defect P D hP hD
  have hdpos : (Y - Y * Y).PosSemidef := by
    change (P * D * P - (P * D * P) * (P * D * P)).PosSemidef
    rw [hd]
    exact posSemidef_conjTranspose_mul_self _
  have hdtrace : (Y - Y * Y).trace = ‖(1 - P) * D * P‖ ^ 2 := by
    change (P * D * P - (P * D * P) * (P * D * P)).trace = _
    rw [hd, Gram.frobenius_sq_eq_trace]
  obtain ⟨B, hB, hPB, hBP, -, herr⟩ := exists_supported_projection_rounding Y P hY hP hPY
  obtain ⟨htr, hsq⟩ := herr hdpos
  rw [hdtrace] at htr hsq
  exact ⟨B, hB, hPB, hBP, htr, hsq⟩

/-- Rounding a compression of one projection by another, in the form of
sprint 173 Agate (C). -/
theorem exists_compression_projection (P D : Matrix n n ℝ)
    (hP : Capacity.Edge.IsProjection P) (hD : Capacity.Edge.IsProjection D) :
    ∃ B, Capacity.Edge.IsProjection B ∧ P * B = B ∧ B * P = B ∧
      |(P * D * P).trace - B.trace| ≤ 2 * ‖(1 - P) * D * P‖ ^ 2 ∧
      ‖P * D * P - B‖ ≤ 2 * ‖(1 - P) * D * P‖ := by
  obtain ⟨B, hB, hPB, hBP, htr, hsq⟩ := exists_compression_projection_sq P D hP hD
  refine ⟨B, hB, hPB, hBP, htr, ?_⟩
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  linarith [norm_nonneg ((1 - P) * D * P)]

private theorem trace_mul_le_left (P Q : Matrix n n ℝ)
    (hP : Capacity.Edge.IsProjection P) (hQ : Capacity.Edge.IsProjection Q) :
    (P * Q).trace ≤ P.trace := by
  have hc := Capacity.Edge.complement_projection Q hQ
  have hform : ((1 - Q) * P)ᴴ * ((1 - Q) * P) = P * (1 - Q) * P := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hP.1, hc.1]
    calc
      _ = P * ((1 - Q) * (1 - Q)) * P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc.2]
  have h := (posSemidef_conjTranspose_mul_self ((1 - Q) * P)).trace_nonneg
  rw [hform, trace_mul_cycle, hP.2, mul_sub, mul_one, trace_sub] at h
  exact sub_nonneg.mp h

/-- The trace difference of two projections costs at most their squared
Frobenius distance. -/
theorem abs_trace_sub_le_frobenius_sq (P Q : Matrix n n ℝ)
    (hP : Capacity.Edge.IsProjection P) (hQ : Capacity.Edge.IsProjection Q) :
    |P.trace - Q.trace| ≤ ‖P - Q‖ ^ 2 := by
  have hp := trace_mul_le_left P Q hP hQ
  have hq := trace_mul_le_left Q P hQ hP
  rw [trace_mul_comm Q P] at hq
  have hsq : ‖P - Q‖ ^ 2 = P.trace + Q.trace - 2 * (P * Q).trace := by
    rw [Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial, transpose_sub,
      hP.1, hQ.1, sub_mul, mul_sub, mul_sub, hP.2, hQ.2]
    simp only [trace_sub, trace_mul_comm Q P]
    ring
  rw [hsq, abs_le]
  constructor <;> linarith

end Networks.MatrixRound
