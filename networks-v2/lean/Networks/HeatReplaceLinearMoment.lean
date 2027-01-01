import Networks.HeatReplaceLinearCenter
import Networks.HeatReplaceLinearCoupling
import Networks.CutCovarianceMoments

/-! Covariance bounds for applying a replacement coefficient to reference noise. -/

noncomputable section

namespace Networks.HeatReplace

open Letters.Channel Matrix MeasureTheory
open scoped InnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

private theorem trace_secondMoment {X : Ω → Space n} (hX : MemLp X 2 μ) :
    (CutCovariance.secondMoment μ X).trace = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  simp only [CutCovariance.secondMoment, trace, diag_apply, of_apply]
  simp_rw [EuclideanSpace.real_norm_sq_eq, pow_two]
  rw [integral_finsetSum Finset.univ]
  intro i _
  exact (Capacity.Channel.memLp_coordinate hX i).integrable_mul
    (Capacity.Channel.memLp_coordinate hX i)

/-- A deterministic coefficient sends noise with second moment at most `cI`
to a vector of energy at most `c` times its squared Frobenius norm. -/
theorem integral_sq_apply_le_froSq [IsProbabilityMeasure μ] {X : Ω → Space n} (hX : MemLp X 2 μ)
    (B : Matrix (Fin n) (Fin n) ℝ) {c : ℝ}
    (hC : (c • (1 : Matrix (Fin n) (Fin n) ℝ) - CutCovariance.secondMoment μ X).PosSemidef) :
    (∫ ω, ‖B.toEuclideanLin (X ω)‖ ^ 2 ∂μ) ≤ c * froSq B := by
  have hBX : MemLp (fun ω => B.toEuclideanLin (X ω)) 2 μ :=
    hX.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap
  rw [← trace_secondMoment hBX, CutCovariance.secondMoment_linear B hX]
  have h := (hC.conjTranspose_mul_mul_same Bᵀ).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul, trace_mul_comm B Bᵀ] at h
  rw [froSq, conjTranspose_eq_transpose_of_trivial]
  linarith only [h]

/-- For a finite label and conditionally sampled noise, a common bound on the
conditional second moments gives the same Frobenius estimate after averaging.
Independent centered noise with covariance at most `cI` supplies this bound. -/
theorem weighted_integral_sq_apply_le_froSq {A : Type*} [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (ν : A → Measure Ω)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) (X : A → Ω → Space n) (hX : ∀ a, MemLp (X a) 2 (ν a))
    (B : A → Matrix (Fin n) (Fin n) ℝ) {c : ℝ}
    (hC : ∀ a, (c • (1 : Matrix (Fin n) (Fin n) ℝ) -
      CutCovariance.secondMoment (ν a) (X a)).PosSemidef) :
    (∑ a, p a * ∫ ω, ‖(B a).toEuclideanLin (X a ω)‖ ^ 2 ∂ν a) ≤
      c * ∑ a, p a * froSq (B a) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_left_comm c]
  let := hν a
  exact mul_le_mul_of_nonneg_left (integral_sq_apply_le_froSq (hX a) (B a) (hC a)) (hp a)

/-- The selected directions and the centered low coefficient both preserve the
common Frobenius energy bound after applying conditionally centered noise. -/
theorem weighted_integral_sq_linear_parts_le {A : Type*} [Fintype A]
    (p : A → ℝ) (hp₀ : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1)
    (ν : A → Measure Ω) (hν : ∀ a, IsProbabilityMeasure (ν a))
    (X : A → Ω → Space n) (hX : ∀ a, MemLp (X a) 2 (ν a))
    {M : A → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ a, (M a).IsHermitian) (h : ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ a, (c • (1 : Matrix (Fin n) (Fin n) ℝ) -
      CutCovariance.secondMoment (ν a) (X a)).PosSemidef) :
    (∑ a, p a * ∫ ω, ‖(highPart h (hM a)).toEuclideanLin (X a ω)‖ ^ 2 ∂ν a) ≤
      c * ∑ a, p a * froSq (M a) ∧
    (∑ a, p a * ∫ ω, ‖(centeredLow p h hM a).toEuclideanLin (X a ω)‖ ^ 2 ∂ν a) ≤
      c * ∑ a, p a * froSq (M a) := by
  constructor
  · apply (weighted_integral_sq_apply_le_froSq p hp₀ ν hν X hX _ hC).trans
    apply mul_le_mul_of_nonneg_left _ hc
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (froSq_highPart_le h (hM a)) (hp₀ a)
  · apply (weighted_integral_sq_apply_le_froSq p hp₀ ν hν X hX _ hC).trans
    exact mul_le_mul_of_nonneg_left (weighted_froSq_centeredLow_le hM hp₀ hp) hc

/-- The noise projected on the high modes has energy at most the variance cap
times the expected rank of the high projection. -/
theorem weighted_integral_sq_projection_le_rank {A : Type*} [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (ν : A → Measure Ω)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) (X : A → Ω → Space n)
    (hX : ∀ a, MemLp (X a) 2 (ν a))
    {M : A → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ a, (M a).IsHermitian) (h : ℝ) {c : ℝ}
    (hC : ∀ a, (c • (1 : Matrix (Fin n) (Fin n) ℝ) -
      CutCovariance.secondMoment (ν a) (X a)).PosSemidef) :
    (∑ a, p a * ∫ ω, ‖(highProjection h (hM a)).toEuclideanLin (X a ω)‖ ^ 2 ∂ν a) ≤
      c * ∑ a, p a * ((highProjection h (hM a)).rank : ℝ) := by
  simpa only [froSq_highProjection] using
    weighted_integral_sq_apply_le_froSq p hp ν hν X hX (fun a => highProjection h (hM a)) hC

/-- Cauchy–Schwarz for the centered high spectral term. The sums in the
second product are over the independent label with weights `q`. -/
theorem abs_integral_centered_high_le {A : Type*} [Fintype A]
    (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (aObs : Ω → A)
    {M : A → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ a, (M a).IsHermitian) (h : ℝ)
    {δ G : Ω → Space n} (hδ : MemLp δ 2 μ) (hG : MemLp G 2 μ)
    (hPδ : MemLp (fun ω => (highProjection h (hM (aObs ω))).toEuclideanLin (δ ω)) 2 μ)
    (hHG : MemLp (fun ω => (highPart h (hM (aObs ω))).toEuclideanLin (G ω)) 2 μ) :
    |∫ ω, ⟪δ ω,
      (highPart h (hM (aObs ω)) - ∑ a, q a • highPart h (hM a)).toEuclideanLin (G ω)⟫_ℝ ∂μ| ≤
      secondMomentRoot μ (fun ω => (highProjection h (hM (aObs ω))).toEuclideanLin (δ ω)) *
        secondMomentRoot μ (fun ω => (highPart h (hM (aObs ω))).toEuclideanLin (G ω)) +
      Real.sqrt (∑ a, q a * ∫ ω, ‖(highProjection h (hM a)).toEuclideanLin (δ ω)‖ ^ 2 ∂μ) *
        Real.sqrt (∑ a, q a * ∫ ω, ‖(highPart h (hM a)).toEuclideanLin (G ω)‖ ^ 2 ∂μ) := by
  let P (a : A) := (highProjection h (hM a)).toEuclideanLin.toContinuousLinearMap
  let Y (a : A) (ω : Ω) := (highPart h (hM a)).toEuclideanLin (G ω)
  have hP (a : A) (x y : Space n) : ⟪P a x, y⟫_ℝ = ⟪x, P a y⟫_ℝ :=
    highProjection_inner h (hM a) x y
  have hPY (a : A) (ω : Ω) : P a (Y a ω) = Y a ω :=
    highProjection_apply_highPart h (hM a) (G ω)
  have hY (a : A) : MemLp (Y a) 2 μ :=
    hG.continuousLinearMap_comp (highPart h (hM a)).toEuclideanLin.toContinuousLinearMap
  have e (ω : Ω) :
      (highPart h (hM (aObs ω)) - ∑ a, q a • highPart h (hM a)).toEuclideanLin (G ω) =
        Y (aObs ω) ω - ∑ a, q a • Y a ω := by
    simp only [Y, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
  simp_rw [e]
  exact abs_integral_projected_sub_mean_le (P := fun ω => P (aObs ω)) hδ hHG hPδ
    (ae_of_all _ (fun ω => hP (aObs ω))) (ae_of_all _ (fun ω => hPY (aObs ω) ω))
    q hq P Y hY hP (fun a => ae_of_all _ (hPY a))

end Networks.HeatReplace
