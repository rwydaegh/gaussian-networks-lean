import Networks.HeatFlowDerivative
import Networks.HeatFlowIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Networks.HeatFlowContinuity

/-! Common Gaussian envelopes give domination of entropy derivatives and
Fisher information along positive covariance paths. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Networks.HeatFlow

open Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

private theorem abs_heatKernel_le {p : Ω → ℝ} (X : Ω → Space n) (H B : CovMatrix n)
    (y : Space n) {C : ℝ} (hh : ∀ i j, |pdfHessian p X H y i j| ≤ C) :
    |heatKernel p X H B y| ≤ (∑ i, ∑ j, |B i j|) * C / 2 := by
  rw [heatKernel, abs_div, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ i, |∑ j, B i j * pdfHessian p X H y i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |B i j| * C := by
      apply Finset.sum_le_sum
      intro i hi
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hh i j) (abs_nonneg _)
    _ = _ := by simp_rw [Finset.sum_mul]

theorem abs_entropyKernel_le {p : Ω → ℝ} (X : Ω → Space n) {H B : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {M R D L c : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hP : ∀ i j, |H⁻¹ i j| ≤ M) (hX : ∀ ω, ‖X ω‖ ≤ R)
    (y : Space n)
    (hdecay : mixtureDensity p X H y ≤ D * Real.exp (-c * ‖y‖ ^ 2))
    (hlog : |Real.log (mixtureDensity p X H y)| ≤ L * (1 + ‖y‖ ^ 2)) :
    |entropyKernel p X H B y| ≤
      ((∑ i, ∑ j, |B i j|) * D * (2 * ((n : ℝ) * M * (1 + R)) ^ 2 + M) * (L + 1) / 2) *
        ((1 + ‖y‖ ^ 2) ^ 2 * Real.exp (-c * ‖y‖ ^ 2)) := by
  let C := (2 * ((n : ℝ) * M * (1 + R)) ^ 2 + M)
  let F := mixtureDensity p X H y
  let q := 1 + ‖y‖ ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hF := (mixtureDensity_pos X hH hp hp1 y).le
  have hh (i j : Fin n) : |pdfHessian p X H y i j| ≤ F * (C * q) :=
    abs_pdfHessian_le X hH hp hM hR hP hX y i j
  have hl : |Real.log F + 1| ≤ (L + 1) * q := by
    refine (abs_add_le _ _).trans ?_
    have hq1 : 1 ≤ q := by dsimp [q]; linarith [sq_nonneg ‖y‖]
    rw [abs_one, add_mul, one_mul]
    exact add_le_add hlog hq1
  unfold entropyKernel
  rw [abs_neg, abs_mul]
  calc
    _ ≤ ((∑ i, ∑ j, |B i j|) * (F * (C * q)) / 2) * ((L + 1) * q) :=
      mul_le_mul (abs_heatKernel_le X H B y hh) hl (abs_nonneg _) (by positivity)
    _ ≤ ((∑ i, ∑ j, |B i j|) * (D * Real.exp (-c * ‖y‖ ^ 2) * (C * q)) / 2) *
        ((L + 1) * q) := by
      gcongr
    _ = _ := by dsimp [C, q]; ring

theorem hasDerivAt_h0_of_uniform {p : Ω → ℝ} (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {N : ℝ → CovMatrix n} {B : CovMatrix n} {u : ℝ}
    (hN : ∀ᶠ v in 𝓝 u, HasDerivAt N B v)
    (hPD : ∀ᶠ v in 𝓝 u, (N v).PosDef)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hU : ∀ᶠ v in 𝓝 u, (∀ i j, |(N v)⁻¹ i j| ≤ C) ∧
      (∀ y : Space n, mixtureDensity p X (N v) y ≤ C * Real.exp (-c * ‖y‖ ^ 2)) ∧
      (∀ y : Space n, |Real.log (mixtureDensity p X (N v) y)| ≤ C * (1 + ‖y‖ ^ 2))) :
    HasDerivAt (fun v => h0 (mixtureDensity p X (N v))) (fisher p X (N u) * B).trace u := by
  let R := 1 + ∑ ω, ‖X ω‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hX (ω : Ω) : ‖X ω‖ ≤ R := by
    have h := Finset.single_le_sum (f := fun ω => ‖X ω‖)
      (fun z _ => norm_nonneg (X z)) (Finset.mem_univ ω)
    dsimp [R]
    linarith
  let s := {v | HasDerivAt N B v ∧ (N v).PosDef ∧
    (∀ i j, |(N v)⁻¹ i j| ≤ C) ∧
    (∀ y : Space n, mixtureDensity p X (N v) y ≤ C * Real.exp (-c * ‖y‖ ^ 2)) ∧
    (∀ y : Space n, |Real.log (mixtureDensity p X (N v) y)| ≤ C * (1 + ‖y‖ ^ 2))}
  have hs : s ∈ 𝓝 u := hN.and (hPD.and hU)
  have hpos := hPD.self_of_nhds
  have hm (v : ℝ) : Continuous (mixtureDensity p X (N v)) :=
    (contDiff_mixtureDensity p X (N v) 0).continuous
  have hm' : AEStronglyMeasurable (entropyKernel p X (N u) B) volume := by
    have hK : Measurable (heatKernel p X (N u) B) := by
      unfold heatKernel
      have hh (i j : Fin n) : Continuous (fun y => pdfHessian p X (N u) y i j) :=
        continuous_pdfHessian p X (N u) i j
      exact (by fun_prop : Continuous _).measurable
    unfold entropyKernel
    exact (hK.mul ((Real.measurable_log.comp (hm u).measurable).add measurable_const)).neg.aestronglyMeasurable
  let K := ((∑ i, ∑ j, |B i j|) * C * (2 * ((n : ℝ) * C * (1 + R)) ^ 2 + C) * (C + 1) / 2)
  let bound (y : Space n) := K * ((1 + ‖y‖ ^ 2) ^ 2 * Real.exp (-c * ‖y‖ ^ 2))
  refine hasDerivAt_h0_of_domination p X hp hp1 (B := fun _ => B) hs (fun v hv => hv.1)
    (fun v hv => hv.2.1) ?_ (integrable_density_mul_neg_log X hpos hp hp1)
    hm' ?_ ((integrable_radial_poly c hc 2).const_mul K)
    (integrable_pdfGrad X hpos hp hp1)
    (integrable_pdfHessian X hpos hp hp1)
    (integrable_pdfGrad_mul_log X hpos hp hp1)
    (integrable_pdfHessian_mul_log X hpos hp hp1)
    (integrable_pdfGrad_mul_pdfGrad_div X hpos hp hp1)
  · exact Filter.Eventually.of_forall fun v => ((hm v).measurable.mul
      (Real.measurable_log.comp (hm v).measurable).neg).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro y v hv
    simpa only [Real.norm_eq_abs, K, bound] using
      abs_entropyKernel_le X hv.2.1 hp hp1 hC hR hC hv.2.2.1 hX y
        (hv.2.2.2.1 y) (hv.2.2.2.2 y)

/-- The anisotropic de Bruijn identity along a locally affine positive noise
path. Domination follows from local positivity and continuity of the
covariance; the statement needs no bounds on the finite input support. -/
theorem hasDerivAt_h0_of_constant_velocity {p : Ω → ℝ} (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {N : ℝ → CovMatrix n} {B : CovMatrix n} {u : ℝ}
    (hN : ∀ᶠ v in 𝓝 u, HasDerivAt N B v) (hH : (N u).PosDef)
    (hHerm : ∀ᶠ v in 𝓝 u, (N v).IsHermitian) :
    HasDerivAt (fun v => h0 (mixtureDensity p X (N v))) (fisher p X (N u) * B).trace u := by
  have hcN := continuousAt_covPath hN.self_of_nhds
  have hPD := eventually_posDef_of_isHermitian hcN hH hHerm
  obtain ⟨c, hc, C, hC, hU⟩ := exists_mixtureDensity_uniform X hcN hPD hp hp1
  exact hasDerivAt_h0_of_uniform X hp hp1 hN hPD hc hC.le hU

end Networks.HeatFlow
