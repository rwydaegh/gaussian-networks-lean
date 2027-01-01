import Networks.HeatCovarianceInterference
import Networks.HeatPredictFinite
import Mathlib.Analysis.Real.Sqrt

/-! The finite-law Cauchy–Schwarz step for the Gaussian reference cross terms. -/

noncomputable section

open scoped BigOperators InnerProductSpace
open Letters.Channel Matrix

namespace Networks.Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The weighted bilinear form of two vector-valued words. -/
def crossAverage (p : Ω → ℝ) (X Y : Ω → Space n) : ℝ :=
  ∑ ω, p ω * ⟪X ω, Y ω⟫_ℝ

theorem abs_crossAverage_le_sqrt_power (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X Y : Ω → Space n) :
    |crossAverage p X Y| ≤ Real.sqrt (power p X) * Real.sqrt (power p Y) := by
  let f (ω : Ω) := Real.sqrt (p ω) * ‖X ω‖
  let g (ω : Ω) := Real.sqrt (p ω) * ‖Y ω‖
  have hf (ω : Ω) : f ω ^ 2 = p ω * ‖X ω‖ ^ 2 := by
    dsimp [f]
    rw [mul_pow, Real.sq_sqrt (hp ω)]
  have hg (ω : Ω) : g ω ^ 2 = p ω * ‖Y ω‖ ^ 2 := by
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (hp ω)]
  have hfg (ω : Ω) : f ω * g ω = p ω * (‖X ω‖ * ‖Y ω‖) := by
    calc
      f ω * g ω = (Real.sqrt (p ω)) ^ 2 * (‖X ω‖ * ‖Y ω‖) := by
        dsimp [f, g]
        ring
      _ = _ := by rw [Real.sq_sqrt (hp ω)]
  calc
    |crossAverage p X Y| ≤ ∑ ω, |p ω * ⟪X ω, Y ω⟫_ℝ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, f ω * g ω := by
      apply Finset.sum_le_sum
      intro ω _
      rw [hfg, abs_mul, abs_of_nonneg (hp ω)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hp ω)
    _ ≤ _ := by
      simpa only [hf, hg, power] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g

private theorem sqrt_power_map_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (M : Space n →ₗ[ℝ] Space n) (K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ v, ‖M v‖ ≤ K * ‖v‖) (X : Ω → Space n) :
    Real.sqrt (power p (fun ω => M (X ω))) ≤ K * Real.sqrt (power p X) := by
  have hr : power p (fun ω => M (X ω)) ≤ K ^ 2 * power p X := by
    unfold power
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω _
    have h := pow_le_pow_left₀ (norm_nonneg _) (hM (X ω)) 2
    simpa only [mul_pow, mul_left_comm (p ω) (K ^ 2)] using
      mul_le_mul_of_nonneg_left h (hp ω)
  calc
    _ ≤ Real.sqrt (K ^ 2 * power p X) := Real.sqrt_le_sqrt hr
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]

/-- The part of the cross term on the range of a self-adjoint projection
uses the predictor of the first word. Its complementary part uses the
predictor of the second word. The hypotheses state the two identities
provided by conditioning against the respective observations. -/
theorem abs_crossAverage_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (A J Ap Jp : Ω → Space n) (E M : Space n →ₗ[ℝ] Space n)
    (hE : ∀ x y, ⟪E x, y⟫_ℝ = ⟪x, E y⟫_ℝ)
    (K P : ℝ) (hK : 0 ≤ K) (hM : ∀ v, ‖M v‖ ≤ K * ‖v‖)
    (hAp : Real.sqrt (power p Ap) ≤ P) (hJp : Real.sqrt (power p Jp) ≤ P)
    (hA : crossAverage p A (fun ω => E (M (J ω))) =
      crossAverage p Ap (fun ω => E (M (J ω))))
    (hJ : crossAverage p (fun ω => A ω - E (A ω)) (fun ω => M (J ω)) =
      crossAverage p (fun ω => A ω - E (A ω)) (fun ω => M (Jp ω))) :
    |crossAverage p A (fun ω => M (J ω))| ≤
      P * (K * Real.sqrt (power p (fun ω => A ω - E (A ω))) +
        Real.sqrt (power p (fun ω => E (M (J ω))))) := by
  have hsplit : crossAverage p A (fun ω => M (J ω)) =
      crossAverage p (fun ω => A ω - E (A ω)) (fun ω => M (J ω)) +
        crossAverage p A (fun ω => E (M (J ω))) := by
    unfold crossAverage
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    rw [inner_sub_left, hE]
    ring
  have h₁ :
      |crossAverage p (fun ω => A ω - E (A ω)) (fun ω => M (Jp ω))| ≤
        Real.sqrt (power p (fun ω => A ω - E (A ω))) * (K * P) := by
    refine (abs_crossAverage_le_sqrt_power p hp _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (sqrt_power_map_le p hp M K hK hM Jp).trans (mul_le_mul_of_nonneg_left hJp hK)
  have h₂ : |crossAverage p Ap (fun ω => E (M (J ω)))| ≤
      P * Real.sqrt (power p (fun ω => E (M (J ω)))) :=
    (abs_crossAverage_le_sqrt_power p hp _ _).trans
      (mul_le_mul_of_nonneg_right hAp (Real.sqrt_nonneg _))
  rw [hsplit, hA, hJ]
  refine (abs_add_le ..).trans ?_
  calc
    _ ≤ Real.sqrt (power p (fun ω => A ω - E (A ω))) * (K * P) +
        P * Real.sqrt (power p (fun ω => E (M (J ω)))) := add_le_add h₁ h₂
    _ = _ := by ring

/-- A real Hermitian matrix acts self-adjointly on Euclidean space. -/
theorem inner_toEuclideanLin_left {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) (x y : Space n) :
    ⟪E.toEuclideanLin x, y⟫_ℝ = ⟪x, E.toEuclideanLin y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change WithLp.ofLp y ⬝ᵥ (E *ᵥ WithLp.ofLp x) =
    (E *ᵥ WithLp.ofLp y) ⬝ᵥ WithLp.ofLp x
  rw [dotProduct_comm (E *ᵥ WithLp.ofLp y)]
  simpa only [star_trivial] using
    (hE.star_dotProduct_mulVec_comm (WithLp.ofLp x) (WithLp.ofLp y)).symm


theorem crossAverage_comm (p : Ω → ℝ) (X Y : Ω → Space n) :
    crossAverage p X Y = crossAverage p Y X := by
  unfold crossAverage
  apply Finset.sum_congr rfl
  intro ω _
  rw [real_inner_comm]

/-- A test word determined by the conditioning label sees only the
conditional mean of the other word. -/
theorem crossAverage_meanGiven_left {U : Type*} [Fintype U]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (observe : Ω → U) (X : Ω → Space n) (Y : U → Space n) :
    crossAverage p X (Y ∘ observe) =
      crossAverage p (fun ω => meanGiven p observe X (observe ω)) (Y ∘ observe) := by
  classical
  unfold crossAverage
  change (∑ ω, p ω * ⟪X ω, Y (observe ω)⟫_ℝ) =
    ∑ ω, p ω * ⟪meanGiven p observe X (observe ω), Y (observe ω)⟫_ℝ
  rw [← HeatPosterior.marginal_sum_mul p observe
    (fun u => ⟪meanGiven p observe X u, Y u⟫_ℝ)]
  simp_rw [← real_inner_smul_left, marginal_smul_meanGiven hp, sum_inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  symm
  rw [Finset.sum_eq_single (observe ω)]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

private theorem meanGiven_linearMap {U : Type*} (p : Ω → ℝ)
    (observe : Ω → U) (X : Ω → Space n) (M : Space n →ₗ[ℝ] Space n) (u : U) :
    meanGiven p observe (fun ω => M (X ω)) u = M (meanGiven p observe X u) := by
  classical
  unfold meanGiven
  rw [map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : observe ω = u <;> simp [h]

/-- The cross bound in terms of actual finite conditional means.
The two labels encode the first word and the words available for predicting it. -/
theorem abs_crossAverage_meanGiven_le {U W : Type*} [Fintype U] [Fintype W]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → U) (rest : Ω → W)
    (a : U → Space n) (j : W → Space n) (E M : Space n →ₗ[ℝ] Space n)
    (hE : ∀ x y, ⟪E x, y⟫_ℝ = ⟪x, E y⟫_ℝ)
    (K P : ℝ) (hK : 0 ≤ K) (hM : ∀ v, ‖M v‖ ≤ K * ‖v‖)
    (hAp : weightedL2 p (fun ω => meanGiven p rest (a ∘ observe) (rest ω)) ≤ P)
    (hJp : weightedL2 p (fun ω => meanGiven p observe (j ∘ rest) (observe ω)) ≤ P) :
    |crossAverage p (a ∘ observe) (fun ω => M (j (rest ω)))| ≤
      P * (K * Real.sqrt (power p (fun ω => a (observe ω) - E (a (observe ω)))) +
        Real.sqrt (power p (fun ω => E (M (j (rest ω)))))) := by
  apply abs_crossAverage_le p hp (a ∘ observe) (j ∘ rest)
    (fun ω => meanGiven p rest (a ∘ observe) (rest ω))
    (fun ω => meanGiven p observe (j ∘ rest) (observe ω))
    E M hE K P hK hM hAp hJp
  · exact crossAverage_meanGiven_left p hp rest (a ∘ observe) (fun w => E (M (j w)))
  · rw [crossAverage_comm p (fun ω => (a ∘ observe) ω - E ((a ∘ observe) ω)),
        crossAverage_comm p (fun ω => (a ∘ observe) ω - E ((a ∘ observe) ω))]
    simpa only [meanGiven_linearMap, Function.comp_def] using crossAverage_meanGiven_left p hp observe
      (fun ω => M ((j ∘ rest) ω)) (fun u => a u - E (a u))

/-- The conditional cross bound for coordinate-matrix reference operators. -/
theorem abs_crossAverage_toEuclideanLin_le {U W : Type*} [Fintype U] [Fintype W]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → U) (rest : Ω → W)
    (a : U → Space n) (j : W → Space n) (E M : Matrix (Fin n) (Fin n) ℝ)
    (hE : E.IsHermitian) (K P : ℝ) (hK : 0 ≤ K)
    (hM : ∀ v, ‖M.toEuclideanLin v‖ ≤ K * ‖v‖)
    (hAp : weightedL2 p (fun ω => meanGiven p rest (a ∘ observe) (rest ω)) ≤ P)
    (hJp : weightedL2 p (fun ω => meanGiven p observe (j ∘ rest) (observe ω)) ≤ P) :
    |crossAverage p (a ∘ observe) (fun ω => M.toEuclideanLin (j (rest ω)))| ≤
      P * (K * Real.sqrt (power p
          (fun ω => a (observe ω) - E.toEuclideanLin (a (observe ω)))) +
        Real.sqrt (power p (fun ω => E.toEuclideanLin (M.toEuclideanLin (j (rest ω)))))) :=
  abs_crossAverage_meanGiven_le p hp observe rest a j E.toEuclideanLin M.toEuclideanLin
    (inner_toEuclideanLin_left hE) K P hK hM hAp hJp


/-- The trace against a covariance is the expected centered quadratic form. -/
theorem trace_mul_covariance_eq_crossAverage (p : Ω → ℝ) (X : Ω → Space n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (M * covariance p X) =
      crossAverage p (center p X) (fun ω => M.toEuclideanLin (center p X ω)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, covariance, Finset.mul_sum,
    crossAverage, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, dotProduct, Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Ω))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The mixed covariance contributes twice the cross average against a
Hermitian precision matrix. -/
theorem trace_mul_covariance_add_cross (p : Ω → ℝ) (X Y : Ω → Space n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    Matrix.trace (M * (covariance p (fun ω => X ω + Y ω) -
      covariance p X - covariance p Y)) =
      2 * crossAverage p (center p X) (fun ω => M.toEuclideanLin (center p Y ω)) := by
  have hc (ω : Ω) : center p (fun ω => X ω + Y ω) ω = center p X ω + center p Y ω := by
    ext i
    change X ω i + Y ω i - ∑ z, p z * (X z i + Y z i) =
      (X ω i - ∑ z, p z * X z i) + (Y ω i - ∑ z, p z * Y z i)
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  simp only [Matrix.mul_sub, Matrix.trace_sub, trace_mul_covariance_eq_crossAverage,
    crossAverage, hc, map_add, inner_add_left, inner_add_right, mul_add, Finset.sum_add_distrib]
  have hsymm (ω : Ω) :
      ⟪center p Y ω, M.toEuclideanLin (center p X ω)⟫_ℝ =
        ⟪center p X ω, M.toEuclideanLin (center p Y ω)⟫_ℝ := by
    rw [← inner_toEuclideanLin_left hM, real_inner_comm]
  simp only [hsymm]
  ring


/-- The covariance trace identity when the second word has a scalar gain. -/
theorem trace_mul_covariance_add_smul_cross (p : Ω → ℝ) (X Y : Ω → Space n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (a : ℝ) :
    Matrix.trace (M * (covariance p (fun ω => X ω + a • Y ω) -
      covariance p X - a ^ 2 • covariance p Y)) =
      2 * a * crossAverage p (center p X) (fun ω => M.toEuclideanLin (center p Y ω)) := by
  rw [← covariance_smul p Y a, trace_mul_covariance_add_cross p X _ M hM]
  have hc : center p (fun ω => a • Y ω) = fun ω => a • center p Y ω := by
    funext ω
    ext i
    change a * Y ω i - ∑ z, p z * (a * Y z i) = a * (Y ω i - ∑ z, p z * Y z i)
    simp only [mul_sub, Finset.mul_sum, mul_left_comm (p _) a]
  rw [hc]
  simp only [crossAverage, map_smul, real_inner_smul_right]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- Two precision factors around the covariance correction give the cross
average with the squared precision. -/
theorem trace_covariance_add_sqrt_cross_mul (p : Ω → ℝ) (X Y : Ω → Space n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.trace (M * (covariance p (fun ω => X ω + Real.sqrt t • Y ω) -
      covariance p X - t • covariance p Y) * M) =
      2 * Real.sqrt t *
        crossAverage p (center p X) (fun ω => (M ^ 2).toEuclideanLin (center p Y ω)) := by
  rw [Matrix.trace_mul_cycle, ← pow_two]
  simpa only [Real.sq_sqrt ht] using
    trace_mul_covariance_add_smul_cross p X Y (M ^ 2) (hM.pow 2) (Real.sqrt t)

end Networks.Heat
