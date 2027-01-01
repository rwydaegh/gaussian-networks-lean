import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Spectral truncation of the centered first-degree coefficient in the replacement proof. -/

noncomputable section

namespace Networks.HeatReplace

open Matrix Unitary
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- The squared Frobenius norm. The matrix norm in this module is the operator norm. -/
def froSq (M : Matrix ι ι ℝ) : ℝ := (Mᴴ * M).trace

theorem froSq_eq_sum (M : Matrix ι ι ℝ) : froSq M = ∑ i, ∑ j, (M i j) ^ 2 := by
  simp only [froSq, trace, diag_apply, pow_two]
  exact Finset.sum_comm

theorem froSq_nonneg (M : Matrix ι ι ℝ) : 0 ≤ froSq M :=
  (posSemidef_conjTranspose_mul_self M).trace_nonneg

variable [DecidableEq ι] {M : Matrix ι ι ℝ}

private theorem conjugate_trace (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (conjStarAlgAut ℝ _ U A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

private def inEigenbasis (hM : M.IsHermitian) (d : ι → ℝ) : Matrix ι ι ℝ :=
  conjStarAlgAut ℝ _ hM.eigenvectorUnitary (diagonal d)

private theorem inEigenbasis_eigenvalues (hM : M.IsHermitian) :
    inEigenbasis hM hM.eigenvalues = M := by
  have h := hM.conjStarAlgAut_star_eigenvectorUnitary
  rw [← conjStarAlgAut_symm] at h
  exact ((conjStarAlgAut ℝ _ hM.eigenvectorUnitary).symm_apply_eq).mp h |>.symm

private theorem froSq_inEigenbasis (hM : M.IsHermitian) (d : ι → ℝ) :
    froSq (inEigenbasis hM d) = ∑ i, (d i) ^ 2 := by
  rw [froSq, inEigenbasis, ← star_eq_conjTranspose, ← map_star, ← map_mul,
    conjugate_trace, star_eq_conjTranspose, diagonal_conjTranspose]
  simp only [star_trivial, diagonal_mul_diagonal, trace_diagonal, pow_two]

private def highIndicator (h : ℝ) (hM : M.IsHermitian) (i : ι) : ℝ :=
  if h < |hM.eigenvalues i| then 1 else 0

private def highEigenvalue (h : ℝ) (hM : M.IsHermitian) (i : ι) : ℝ :=
  if h < |hM.eigenvalues i| then hM.eigenvalues i else 0

private def lowEigenvalue (h : ℝ) (hM : M.IsHermitian) (i : ι) : ℝ :=
  if h < |hM.eigenvalues i| then 0 else hM.eigenvalues i

/-- The spectral projection onto the directions with eigenvalue magnitude strictly above `h`. -/
def highProjection (h : ℝ) (hM : M.IsHermitian) : Matrix ι ι ℝ :=
  inEigenbasis hM (highIndicator h hM)

/-- The part supported on the high spectral directions. -/
def highPart (h : ℝ) (hM : M.IsHermitian) : Matrix ι ι ℝ :=
  inEigenbasis hM (highEigenvalue h hM)

/-- The part with eigenvalue magnitudes at most `h`. -/
def lowPart (h : ℝ) (hM : M.IsHermitian) : Matrix ι ι ℝ :=
  inEigenbasis hM (lowEigenvalue h hM)

theorem highProjection_posSemidef (h : ℝ) (hM : M.IsHermitian) :
    (highProjection h hM).PosSemidef := by
  rw [highProjection, inEigenbasis, conjStarAlgAut_apply,
    (isUnit_coe (U := hM.eigenvectorUnitary)).posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff]
  intro i
  unfold highIndicator
  split <;> norm_num

theorem highProjection_sq (h : ℝ) (hM : M.IsHermitian) :
    highProjection h hM * highProjection h hM = highProjection h hM := by
  simp only [highProjection, inEigenbasis, ← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  unfold highIndicator
  split <;> norm_num

theorem highProjection_mul (h : ℝ) (hM : M.IsHermitian) :
    highProjection h hM * M = highPart h hM := by
  conv_lhs => arg 2; rw [← inEigenbasis_eigenvalues hM]
  simp only [highProjection, highPart, inEigenbasis, ← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  unfold highIndicator highEigenvalue
  split <;> simp

theorem highProjection_mul_highPart (h : ℝ) (hM : M.IsHermitian) :
    highProjection h hM * highPart h hM = highPart h hM := by
  rw [← highProjection_mul h hM, ← mul_assoc, highProjection_sq]

theorem highProjection_inner (h : ℝ) (hM : M.IsHermitian) (x y : EuclideanSpace ℝ ι) :
    ⟪(highProjection h hM).toEuclideanLin x, y⟫_ℝ =
      ⟪x, (highProjection h hM).toEuclideanLin y⟫_ℝ :=
  (isSymmetric_toEuclideanLin_iff.mpr (highProjection_posSemidef h hM).isHermitian) x y

theorem highProjection_apply_highPart (h : ℝ) (hM : M.IsHermitian) (x : EuclideanSpace ℝ ι) :
    (highProjection h hM).toEuclideanLin ((highPart h hM).toEuclideanLin x) =
      (highPart h hM).toEuclideanLin x := by
  have he := congrArg (fun N : Matrix ι ι ℝ => N.toEuclideanLin x)
    (highProjection_mul_highPart h hM)
  simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using he

theorem highPart_add_lowPart (h : ℝ) (hM : M.IsHermitian) :
    highPart h hM + lowPart h hM = M := by
  conv_rhs => rw [← inEigenbasis_eigenvalues hM]
  simp only [highPart, lowPart, inEigenbasis, ← map_add, diagonal_add]
  congr 2
  funext i
  unfold highEigenvalue lowEigenvalue
  split <;> simp

theorem lowPart_eq_sub (h : ℝ) (hM : M.IsHermitian) :
    lowPart h hM = M - highPart h hM := by
  calc
    lowPart h hM = (highPart h hM + lowPart h hM) - highPart h hM := by abel
    _ = M - highPart h hM := congrArg (· - highPart h hM) (highPart_add_lowPart h hM)

theorem froSq_highPart_add_lowPart (h : ℝ) (hM : M.IsHermitian) :
    froSq (highPart h hM) + froSq (lowPart h hM) = froSq M := by
  conv_rhs => rw [← inEigenbasis_eigenvalues hM]
  simp only [highPart, lowPart, froSq_inEigenbasis, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold highEigenvalue lowEigenvalue
  split <;> simp

theorem froSq_highPart_le (h : ℝ) (hM : M.IsHermitian) :
    froSq (highPart h hM) ≤ froSq M := by
  linarith only [froSq_nonneg (lowPart h hM), froSq_highPart_add_lowPart h hM]

theorem froSq_lowPart_le (h : ℝ) (hM : M.IsHermitian) :
    froSq (lowPart h hM) ≤ froSq M := by
  linarith only [froSq_nonneg (highPart h hM), froSq_highPart_add_lowPart h hM]

/-- The low matrix has operator norm at most the cutoff. -/
theorem norm_lowPart_le {h : ℝ} (hh : 0 ≤ h) (hM : M.IsHermitian) :
    ‖lowPart h hM‖ ≤ h := by
  rw [lowPart, inEigenbasis, conjStarAlgAut_apply]
  change ‖(hM.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (lowEigenvalue h hM) *
    (star hM.eigenvectorUnitary : unitary (Matrix ι ι ℝ))‖ ≤ h
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hh).mpr
  intro i
  rw [Real.norm_eq_abs, lowEigenvalue]
  split
  · simpa using hh
  · exact le_of_not_gt ‹¬ h < |hM.eigenvalues i|›

private theorem rank_inEigenbasis (hM : M.IsHermitian) (d : ι → ℝ) :
    (inEigenbasis hM d).rank = (diagonal d).rank := by
  apply le_antisymm
  · rw [inEigenbasis, conjStarAlgAut_apply]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have he : conjStarAlgAut ℝ _ (star hM.eigenvectorUnitary) (inEigenbasis hM d) =
        diagonal d := by
      rw [inEigenbasis, ← conjStarAlgAut_symm, StarAlgEquiv.symm_apply_apply]
    rw [← he, conjStarAlgAut_apply]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- For this projection, trace equals the rank used in the high-direction bound. -/
theorem trace_highProjection (h : ℝ) (hM : M.IsHermitian) :
    (highProjection h hM).trace = ((highProjection h hM).rank : ℝ) := by
  classical
  rw [highProjection, rank_inEigenbasis, rank_diagonal, inEigenbasis,
    conjugate_trace, trace_diagonal, Fintype.card_subtype]
  calc
    _ = ∑ i, if highIndicator h hM i ≠ 0 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      unfold highIndicator
      split <;> norm_num
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem froSq_highProjection (h : ℝ) (hM : M.IsHermitian) :
    froSq (highProjection h hM) = ((highProjection h hM).rank : ℝ) := by
  rw [froSq, (highProjection_posSemidef h hM).isHermitian.eq, highProjection_sq, trace_highProjection]

/-- Each selected direction contributes at least `h²` to the Frobenius norm squared. -/
theorem rank_highProjection_le {h : ℝ} (hh : 0 < h) (hM : M.IsHermitian) :
    ((highProjection h hM).rank : ℝ) ≤ froSq M / h ^ 2 := by
  rw [← trace_highProjection, le_div_iff₀ (sq_pos_of_pos hh)]
  conv_rhs => rw [← inEigenbasis_eigenvalues hM]
  rw [froSq_inEigenbasis, highProjection, inEigenbasis, conjugate_trace,
    trace_diagonal, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  unfold highIndicator
  split
  · rename_i hi
    rw [one_mul, ← sq_abs (hM.eigenvalues i)]
    exact (sq_le_sq₀ hh.le (abs_nonneg _)).mpr hi.le
  · simpa only [zero_mul] using sq_nonneg (hM.eigenvalues i)

end Networks.HeatReplace
