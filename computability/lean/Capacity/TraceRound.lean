import Capacity.Threshold
import Capacity.Tangent
import Mathlib.Analysis.Matrix.PosDef

/-! Spectral threshold rounding for the trace coefficient in the entropy bound. -/

noncomputable section

namespace Capacity

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covariance function appearing in the first-order entropy coefficient. -/
def matrixTheta (X : Matrix ι ι ℝ) : Matrix ι ι ℝ := X * (1 + X)⁻¹

/-- The first-order entropy coefficient before rounding the covariance. -/
def matrixCovarianceCoefficient (X D F : Matrix ι ι ℝ) : ℝ :=
  (3 / 2) * (matrixTheta X - (1 / 2 : ℝ) • X).trace -
    (matrixTheta X * D * (1 - X) * D).trace -
    (1 / 2) * (F * (1 - X)).trace

private theorem trace_right_diagonal (a : ι → ℝ) (M : Matrix ι ι ℝ) :
    (M * diagonal a).trace = ∑ i, M i i * a i := by
  simp only [trace, diag_apply, mul_diagonal]

private theorem trace_cross (x y : ι → ℝ) (D : Matrix ι ι ℝ) (hD : Dᵀ = D) :
    (diagonal x * D * diagonal y * D).trace = ∑ i, ∑ j, x i * y j * D i j ^ 2 := by
  simp only [trace, diag_apply, Matrix.mul_apply (M := diagonal x * D * diagonal y) (N := D),
    mul_diagonal, diagonal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (fun M : Matrix ι ι ℝ => M i j) hD
  change D j i = D i j at h
  rw [h]
  ring

omit [DecidableEq ι] in
private theorem frobSq_entries (M : Matrix ι ι ℝ) :
    Tangent.frobSq M = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [Tangent.frobSq, trace, diag_apply, Matrix.mul_apply, transpose_apply, pow_two]
  exact Finset.sum_comm

private theorem projection_coefficient_trace (p : ι → ℝ) (D F : Matrix ι ι ℝ)
    (hp : ∀ i, p i = 0 ∨ p i = 1) :
    2 * projectionCoefficient p D F =
      (F * (diagonal p - 1)).trace - Tangent.frobSq (diagonal p * D * (1 - diagonal p)) := by
  rw [projectionCoefficient_frobenius p D F hp, frobSq_entries,
    ← diagonal_one, diagonal_sub, diagonal_sub, trace_right_diagonal]
  simp only [mul_diagonal, diagonal_mul]

omit [Fintype ι] in
private theorem diagonal_complement (x : ι → ℝ) :
    (1 - diagonal x : Matrix ι ι ℝ) = diagonal (fun i => 1 - x i) := by
  rw [← diagonal_one, diagonal_sub]

private theorem matrix_covariance_coefficient_diagonal (x : ι → ℝ)
    (Xθ D F : Matrix ι ι ℝ) (hD : Dᵀ = D) (hθ : Xθ = diagonal (covarianceTheta ∘ x)) :
    (3 / 2) * (Xθ - (1 / 2 : ℝ) • diagonal x).trace -
      (Xθ * D * (1 - diagonal x) * D).trace -
      (1 / 2) * (F * (1 - diagonal x)).trace = covarianceCoefficient x D F := by
  rw [hθ, diagonal_complement, trace_cross _ _ D hD, trace_right_diagonal,
    ← diagonal_smul, diagonal_sub, trace_diagonal]
  unfold covarianceCoefficient
  have hdiv (a : ℝ) : (1 / 2) * a = a / 2 := by ring
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hdiv]

/-- A common spectral threshold gives an orthogonal projection with coefficient
at least twice the real covariance coefficient. -/
theorem exists_trace_round (X D F : Matrix ι ι ℝ)
    (hX : X.PosSemidef) (hXle : (1 - X).PosSemidef) (hD : (D - 1).PosSemidef) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P * P = P ∧
      2 * matrixCovarianceCoefficient X D F ≤
        (F * (P - 1)).trace - Tangent.frobSq (P * D * (1 - P)) := by
  let U := hX.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star U)
  let x := hX.isHermitian.eigenvalues
  have heX : e X = diagonal x := hX.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have htrace (M : Matrix ι ι ℝ) : (e M).trace = M.trace := by
    unfold e
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have htranspose (M : Matrix ι ι ℝ) : e Mᵀ = (e M)ᵀ := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (map_star e M)
  have hpsd (M : Matrix ι ι ℝ) (hM : M.PosSemidef) : (e M).PosSemidef := by
    simpa only [e, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using
      hM.conjTranspose_mul_mul_same (U : Matrix ι ι ℝ)
  have heXle := hpsd (1 - X) hXle
  rw [map_sub, map_one, heX, diagonal_complement] at heXle
  have hx (i : ι) : x i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hX.eigenvalues_nonneg i, sub_nonneg.mp
      ((posSemidef_diagonal_iff.mp heXle) i)⟩
  have heD := hpsd (D - 1) hD
  rw [map_sub, map_one] at heD
  have heDdiag (i : ι) : 1 ≤ e D i i := by
    have hh := heD.diag_nonneg (i := i)
    simpa only [Matrix.sub_apply, one_apply_eq, sub_nonneg] using hh
  have hsymD : (e D)ᵀ = e D := by
    have hh := isHermitian_iff_isSymm.mp heD.isHermitian
    change (e D - 1)ᵀ = e D - 1 at hh
    rw [transpose_sub, transpose_one] at hh
    exact sub_left_inj.mp hh
  have inj : Function.Injective (fun M => e M) := e.injective
  let r (i : ι) := (1 + x i)⁻¹
  have hinv : (1 + X)⁻¹ = e.symm (diagonal r) := by
    apply inv_eq_right_inv
    apply inj
    change e ((1 + X) * e.symm (diagonal r)) = e 1
    rw [map_mul, map_one, e.apply_symm_apply, map_add, map_one, heX, ← diagonal_one,
      diagonal_add, diagonal_mul_diagonal]
    congr 1
    funext i
    change (1 + x i) * (1 + x i)⁻¹ = 1
    exact mul_inv_cancel₀ (by linarith [(hx i).1])
  have heθ : e (matrixTheta X) = diagonal (covarianceTheta ∘ x) := by
    rw [matrixTheta, map_mul, heX, hinv, e.apply_symm_apply, diagonal_mul_diagonal]
    rfl
  have hphi : matrixCovarianceCoefficient X D F = covarianceCoefficient x (e D) (e F) := by
    unfold matrixCovarianceCoefficient
    rw [← htrace (matrixTheta X - _), ← htrace (matrixTheta X * D * (1 - X) * D),
      ← htrace (F * (1 - X))]
    simp only [map_sub, map_smul, map_mul, map_one, heX]
    exact matrix_covariance_coefficient_diagonal x (e (matrixTheta X)) (e D) (e F) hsymD heθ
  obtain ⟨a, _, ha⟩ := exists_threshold_projection x (e D) (e F) hx heDdiag
  let p := thresholdDiagonal x a
  have hp (i : ι) : p i = 0 ∨ p i = 1 := thresholdDiagonal_binary x a i
  let P := e.symm (diagonal p)
  have heP : e P = diagonal p := e.apply_symm_apply _
  refine ⟨P, inj ?_, inj ?_, ?_⟩
  · change e Pᵀ = e P
    rw [htranspose, heP, diagonal_transpose]
  · change e (P * P) = e P
    rw [map_mul, heP, diagonal_mul_diagonal]
    congr 1
    funext i
    change p i * p i = p i
    rcases hp i with h | h <;> simp [h]
  · rw [hphi, ← htrace (F * (P - 1)), Tangent.frobSq,
      ← htrace ((P * D * (1 - P))ᵀ * (P * D * (1 - P)))]
    simp only [map_mul, htranspose, map_sub, map_one, heP]
    rw [← Tangent.frobSq, ← projection_coefficient_trace p (e D) (e F) hp]
    exact mul_le_mul_of_nonneg_left ha (by norm_num)

end Capacity
