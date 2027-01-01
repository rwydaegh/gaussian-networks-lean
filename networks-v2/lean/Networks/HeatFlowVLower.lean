import Networks.HeatFlowCramer
import Networks.HeatFlowTime
import Networks.HeatCrossFinite
import Networks.HeatVertex
import Networks.HeatCrossExperiment

/-! The covariance and mixed-word corrections in the lower derivative bound
for the original heat path. The entropy derivative is an explicit input. -/

noncomputable section

namespace Networks.HeatFlow

open Matrix Letters.Channel Networks.Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Separate the covariance tail from the two mixed covariance terms. -/
theorem physical_covariance_correction_trace (p : Ω → ℝ) (A L : Ω → Space n)
    (r t u : ℝ) (Z K P : CovMatrix n) (ht : 0 ≤ t) (hP : P.IsHermitian)
    (hK : K = (r + u) • 1 + covariance p A + t • Z)
    (hA : mean p A = 0) (hL : mean p L = 0) :
    (P * (covariance p (fun ω => A ω + Real.sqrt t • L ω) + (r + u) • 1 - K) * P).trace =
      t * (P * (covariance p L - Z) * P).trace +
      2 * Real.sqrt t * crossAverage p A (fun ω => (P ^ 2).toEuclideanLin (L ω)) := by
  have hc : covariance p (fun ω => A ω + Real.sqrt t • L ω) + (r + u) • 1 - K =
      (covariance p (fun ω => A ω + Real.sqrt t • L ω) - covariance p A - t • covariance p L) +
        t • (covariance p L - Z) := by
    rw [hK, smul_sub]
    abel
  have hAc : center p A = A := by funext ω; simp only [center, hA, sub_zero]
  have hLc : center p L = L := by funext ω; simp only [center, hL, sub_zero]
  rw [hc, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [trace_covariance_add_sqrt_cross_mul p A L P hP ht, hAc, hLc]
  ring

/-- The original heat path loses only a covariance-tail term and a mixed-word
term relative to its Gaussian covariance reference. -/
theorem physical_fisher_trace_lower (p : Ω → ℝ) (A L : Ω → Space n)
    {r t u ε Fstar B₀ Dcoeff Ccross : ℝ} {Z K J : CovMatrix n}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hε : 0 ≤ ε) (hF : 0 ≤ Fstar)
    (hDcoeff : 0 ≤ Dcoeff) (hCcross : 0 ≤ Ccross)
    (hA : mean p A = 0) (hL : mean p L = 0)
    (hKdef : K = (r + u) • 1 + covariance p A + t • Z) (hK : K.PosDef)
    (hfloor : (K - (1 / 2 : ℝ) • (1 : CovMatrix n)).PosSemidef)
    (hscore : (J - 2 • K⁻¹ + K⁻¹ *
      (covariance p (fun ω => A ω + Real.sqrt t • L ω) + (r + u) • 1) * K⁻¹).PosSemidef)
    (htailPSD : (covariance p L - Z).PosSemidef)
    (htail : (covariance p L - Z).trace ≤ Dcoeff * B₀)
    (hbudget : t * B₀ ≤ ε * Fstar)
    (hcross : |crossAverage p A (fun ω => (K⁻¹ ^ 2).toEuclideanLin (L ω))| ≤
      Ccross * ε * Fstar) :
    -((4 * Dcoeff + 2 * Ccross) * ε * Fstar) ≤ J.trace - K⁻¹.trace := by
  let D := covariance p (fun ω => A ω + Real.sqrt t • L ω) + (r + u) • 1 - K
  have hPKP : K⁻¹ * K * K⁻¹ = K⁻¹ := by
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hK.det_pos.ne'), one_mul]
  have hs : (J - 2 • K⁻¹ + K⁻¹ * (K + D) * K⁻¹).PosSemidef := by
    have he : K + D = covariance p (fun ω => A ω + Real.sqrt t • L ω) + (r + u) • 1 := by
      dsimp only [D]
      abel
    rw [he]
    exact hscore
  have hlower := score_trace_lower hs hPKP
  have hc := physical_covariance_correction_trace p A L r t u Z K K⁻¹ ht
    hK.isHermitian.inv hKdef hA hL
  change (K⁻¹ * D * K⁻¹).trace = _ at hc
  rw [hc] at hlower
  have hcap := trace_sandwich_le htailPSD (inverse_square_bound_of_half_le hK hfloor)
  have htail' : t * (K⁻¹ * (covariance p L - Z) * K⁻¹).trace ≤
      4 * Dcoeff * (ε * Fstar) := by
    calc
      _ ≤ t * (4 * (Dcoeff * B₀)) :=
        mul_le_mul_of_nonneg_left (hcap.trans (by linarith)) ht
      _ = (4 * Dcoeff) * (t * B₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by positivity)
  have hroot : Real.sqrt t ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one, by simpa using ht1⟩
  have hcross' : 2 * Real.sqrt t *
      crossAverage p A (fun ω => (K⁻¹ ^ 2).toEuclideanLin (L ω)) ≤
      2 * (Ccross * ε * Fstar) := by
    calc
      _ ≤ 2 * Real.sqrt t * (Ccross * ε * Fstar) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcross) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hCcross (mul_nonneg hε hF)]
  nlinarith only [hlower, htail', hcross']

/-- Subtracting the differentiable log-determinant reference turns the actual
entropy derivative into the Fisher trace difference. -/
theorem localVertex_V_hasDerivAt (p : Ω → ℝ) (A B L : Ω → Space n)
    (r t α β : ℝ) (Z : CovMatrix n) (w u : ℝ)
    (hK : ((r + u) • 1 + covariance p A + t • Z).PosDef)
    (hentropy : HasDerivAt
      (fun v => h0 (mixtureDensity p (fun ω => A ω + Real.sqrt t • L ω) ((r + v) • 1)))
      (fisher p (fun ω => A ω + Real.sqrt t • L ω) ((r + u) • 1)).trace u) :
    HasDerivAt (localVertex p A B L r t α β Z w).V
      ((fisher p (fun ω => A ω + Real.sqrt t • L ω) ((r + u) • 1)).trace -
        ((r + u) • 1 + covariance p A + t • Z)⁻¹.trace) u := by
  have hr : HasDerivAt (fun v : ℝ => r + v) 1 u := (hasDerivAt_id u).const_add r
  have hpath : HasDerivAt (fun v : ℝ => (r + v) • (1 : CovMatrix n) + covariance p A + t • Z)
      1 u := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      ((hr.mul_const ((1 : CovMatrix n) i j)).add_const (covariance p A i j)).add_const ((t • Z) i j)
  have hlog := hasDerivAt_log_det hpath hK.det_pos.ne'
  simp only [Matrix.one_mul] at hlog
  exact hentropy.sub hlog

/-- The derivative lower bound for the actual `localVertex.V` path. -/
theorem localVertex_V_deriv_lower (p : Ω → ℝ) (A B L : Ω → Space n)
    (r t α β : ℝ) (Z : CovMatrix n) (w u : ℝ)
    {ε Fstar B₀ Dcoeff Ccross : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hε : 0 ≤ ε) (hF : 0 ≤ Fstar)
    (hDcoeff : 0 ≤ Dcoeff) (hCcross : 0 ≤ Ccross)
    (hA : mean p A = 0) (hL : mean p L = 0)
    (hK : ((r + u) • 1 + covariance p A + t • Z).PosDef)
    (hfloor : (((r + u) • 1 + covariance p A + t • Z) -
      (1 / 2 : ℝ) • (1 : CovMatrix n)).PosSemidef)
    (hscore : let P := ((r + u) • 1 + covariance p A + t • Z)⁻¹
      ((fisher p (fun ω => A ω + Real.sqrt t • L ω) ((r + u) • 1)) -
        2 • P + P * (covariance p (fun ω => A ω + Real.sqrt t • L ω) + (r + u) • 1) * P).PosSemidef)
    (htailPSD : (covariance p L - Z).PosSemidef)
    (htail : (covariance p L - Z).trace ≤ Dcoeff * B₀)
    (hbudget : t * B₀ ≤ ε * Fstar)
    (hcross : |crossAverage p A (fun ω =>
      ((((r + u) • 1 + covariance p A + t • Z)⁻¹) ^ 2).toEuclideanLin (L ω))| ≤
      Ccross * ε * Fstar)
    (hentropy : HasDerivAt
      (fun v => h0 (mixtureDensity p (fun ω => A ω + Real.sqrt t • L ω) ((r + v) • 1)))
      (fisher p (fun ω => A ω + Real.sqrt t • L ω) ((r + u) • 1)).trace u) :
    -((4 * Dcoeff + 2 * Ccross) * ε * Fstar) ≤
      deriv (localVertex p A B L r t α β Z w).V u := by
  rw [(localVertex_V_hasDerivAt p A B L r t α β Z w u hK hentropy).deriv]
  exact physical_fisher_trace_lower p A L ht ht1 hε hF hDcoeff hCcross hA hL rfl hK hfloor
    hscore htailPSD htail hbudget hcross

end Networks.HeatFlow

namespace Networks.Heat.Experiment

open Matrix Letters.Channel Networks.HeatFlow

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {link : CoreScore.Links}

/-- Extract the squared-precision cross estimate from the three reference
cross terms already proved for the centered experiment. -/
theorem cross_squared_precision (X : Experiment V n Δ ε link T) {Ccross s : ℝ}
    (hcross : X.Cross Ccross) (i : V) (hs : 1 / 2 ≤ s) :
    |crossAverage X.q (X.A i) (fun ω =>
      (((s • 1 + X.C i + Lupin.physicalT link • X.Z i)⁻¹) ^ 2).toEuclideanLin (X.L i ω))| ≤
      Ccross * ε * X.Fstar i := by
  have h := hcross i s hs
  dsimp only at h
  refine le_trans ?_ h
  exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))

end Networks.Heat.Experiment
