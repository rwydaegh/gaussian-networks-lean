import Networks.HeatFlowUniform
import Networks.HeatFlowIntegrable
import Networks.HeatFlowTime
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of the Fisher information matrix on positive noise paths. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Networks.HeatFlow

open Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

private theorem abs_weighted_score_le {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {M R D c : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hP : ∀ i j, |H⁻¹ i j| ≤ M) (hX : ∀ ω, ‖X ω‖ ≤ R)
    (y : Space n) (i j : Fin n)
    (hdecay : mixtureDensity p X H y ≤ D * Real.exp (-c * ‖y‖ ^ 2)) :
    |mixtureDensity p X H y * score p X H y i * score p X H y j| ≤
      (2 * D * ((n : ℝ) * M * (1 + R)) ^ 2) *
        ((1 + ‖y‖ ^ 2) * Real.exp (-c * ‖y‖ ^ 2)) := by
  let C := (n : ℝ) * M * (1 + R)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hs (i : Fin n) : |score p X H y i| ≤ C * (1 + ‖y‖) :=
    abs_score_le_of_components X hH hp hp1 y i
      (fun ω => abs_componentScore_shift_le H hM hR hP (hX ω) y i)
  have h := mul_le_mul (hs i) (hs j) (abs_nonneg _) (by positivity)
  have hF := (mixtureDensity_pos X hH hp hp1 y).le
  have hq : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith only [sq_nonneg (‖y‖ - 1)]
  simp only [abs_mul, abs_of_nonneg hF, mul_assoc]
  calc
    _ ≤ mixtureDensity p X H y * (C * (1 + ‖y‖) * (C * (1 + ‖y‖))) :=
      mul_le_mul_of_nonneg_left h hF
    _ = mixtureDensity p X H y * (C ^ 2 * (1 + ‖y‖) ^ 2) := by ring
    _ ≤ (D * Real.exp (-c * ‖y‖ ^ 2)) * (C ^ 2 * (2 * (1 + ‖y‖ ^ 2))) :=
      mul_le_mul hdecay (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (by positivity)
        (hF.trans hdecay)
    _ = _ := by dsimp [C]; ring

theorem continuousAt_covPath {N : ℝ → CovMatrix n} {B : CovMatrix n} {u : ℝ}
    (hN : HasDerivAt N B u) : ContinuousAt N u := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hN i) j)).continuousAt

theorem continuousAt_score_path {p : Ω → ℝ} (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {N : ℝ → CovMatrix n} {B : CovMatrix n} {u : ℝ}
    (hN : HasDerivAt N B u) (hH : (N u).PosDef) (y : Space n) (i : Fin n) :
    ContinuousAt (fun v => score p X (N v) y i) u := by
  have hInv := continuousAt_covPath (hasDerivAt_matrix_inv hN hH.det_pos.ne')
  have hCoord (i j : Fin n) : ContinuousAt (fun v => (N v)⁻¹ i j) u :=
    continuousAt_pi.mp (continuousAt_pi.mp hInv i) j
  have hGauss (ω : Ω) : ContinuousAt (fun v => gaussianDensity (N v) (y - X ω)) u :=
    (hasDerivAt_gaussianDensity hN hH.det_pos (y - X ω)).continuousAt
  have hC (ω : Ω) : ContinuousAt (fun v => componentScore (N v) (y - X ω) i) u := by
    unfold componentScore Matrix.mulVec dotProduct
    fun_prop
  unfold score pdfGrad
  exact ((by fun_prop : ContinuousAt (fun v => -( -(∑ ω, p ω *
    gaussianDensity (N v) (y - X ω) * componentScore (N v) (y - X ω) i))) u)).div
    (hasDerivAt_mixtureDensity p X hN hH y).continuousAt (mixtureDensity_pos X hH hp hp1 y).ne'

theorem continuousAt_fisher_path {p : Ω → ℝ} (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {N : ℝ → CovMatrix n} {B : CovMatrix n} {u : ℝ}
    (hN : HasDerivAt N B u) (hH : (N u).PosDef)
    (hHerm : ∀ᶠ v in 𝓝 u, (N v).IsHermitian) :
    ContinuousAt (fun v => fisher p X (N v)) u := by
  have hcN := continuousAt_covPath hN
  have hPD := eventually_posDef_of_isHermitian hcN hH hHerm
  obtain ⟨c, hc, M, hM, hU⟩ := exists_mixtureDensity_uniform X hcN hPD hp hp1
  let R := 1 + ∑ ω, ‖X ω‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hX (ω : Ω) : ‖X ω‖ ≤ R := by
    have h := Finset.single_le_sum (f := fun ω => ‖X ω‖)
      (fun z _ => norm_nonneg (X z)) (Finset.mem_univ ω)
    dsimp [R]
    linarith
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  let A := 2 * M * ((n : ℝ) * M * (1 + R)) ^ 2
  let envelope (y : Space n) := A * ((1 + ‖y‖ ^ 2) * Real.exp (-c * ‖y‖ ^ 2))
  unfold fisher
  apply tendsto_integral_filter_of_dominated_convergence envelope
  · filter_upwards [hPD] with v hv
    exact (crossIntegrable_score X hv hp hp1 i j).aestronglyMeasurable
  · filter_upwards [hPD, hU] with v hv hUv
    exact Filter.Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs, envelope, A] using
        abs_weighted_score_le X hv hp hp1 hM.le hR hUv.1 hX y i j (hUv.2.1 y)
  · simpa only [envelope, pow_one] using (integrable_radial_poly (n := n) c hc 1).const_mul A
  · exact Filter.Eventually.of_forall fun y =>
      (((hasDerivAt_mixtureDensity p X hN hH y).continuousAt.mul
        (continuousAt_score_path X hp hp1 hN hH y i)).mul
        (continuousAt_score_path X hp hp1 hN hH y j)).tendsto

theorem continuousAt_relativeFisher_path {p : Ω → ℝ} (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {N K : ℝ → CovMatrix n} {B S : CovMatrix n} {u : ℝ}
    (hN : HasDerivAt N B u) (hH : (N u).PosDef)
    (hHerm : ∀ᶠ v in 𝓝 u, (N v).IsHermitian)
    (hK : HasDerivAt K S u) (hKu : (K u).PosDef) :
    ContinuousAt (fun v => relativeFisher p X (N v) (K v)) u := by
  have hf := continuousAt_fisher_path X hp hp1 hN hH hHerm
  have hi := continuousAt_covPath (hasDerivAt_matrix_inv hK hKu.det_pos.ne')
  have hf' (i j : Fin n) : ContinuousAt (fun v => fisher p X (N v) i j) u :=
    continuousAt_pi.mp (continuousAt_pi.mp hf i) j
  have hi' (i j : Fin n) : ContinuousAt (fun v => (K v)⁻¹ i j) u :=
    continuousAt_pi.mp (continuousAt_pi.mp hi i) j
  unfold relativeFisher Matrix.trace
  simp only [Matrix.diag_apply, Matrix.sub_apply]
  fun_prop

end Networks.HeatFlow
