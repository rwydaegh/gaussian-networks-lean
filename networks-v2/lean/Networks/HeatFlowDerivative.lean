import Networks.HeatFlowTime
import Networks.HeatFlowIBP
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of Gaussian-mixture entropy under an integrable envelope. -/

noncomputable section

namespace Networks.HeatFlow

open Letters.Channel Matrix MeasureTheory Heat Filter
open scoped Topology BigOperators

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

set_option maxHeartbeats 800000

/-- The anisotropic heat operator with covariance velocity `B`. -/
def heatKernel (p : Ω → ℝ) (X : Ω → Space n) (H B : CovMatrix n)
    (y : Space n) : ℝ :=
  (∑ i, ∑ j, B i j * pdfHessian p X H y i j) / 2

/-- Time derivative of the differential-entropy integrand. -/
def entropyKernel (p : Ω → ℝ) (X : Ω → Space n) (H B : CovMatrix n)
    (y : Space n) : ℝ :=
  -(heatKernel p X H B y * (Real.log (mixtureDensity p X H y) + 1))

theorem hasDerivAt_entropyIntegrand (p : Ω → ℝ) (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {N : ℝ → CovMatrix n} {B : CovMatrix n} {u : ℝ}
    (hN : HasDerivAt N B u) (hpos : (N u).PosDef) (y : Space n) :
    HasDerivAt (fun v => mixtureDensity p X (N v) y *
      -Real.log (mixtureDensity p X (N v) y))
      (entropyKernel p X (N u) B y) u := by
  have hd := hasDerivAt_mixtureDensity p X hN hpos y
  change HasDerivAt (fun v => mixtureDensity p X (N v) y)
    (heatKernel p X (N u) B y) u at hd
  have hn := (mixtureDensity_pos X hpos hp hp1 y).ne'
  have h := hd.mul (hd.log hn).neg
  change HasDerivAt (fun v => mixtureDensity p X (N v) y *
    -Real.log (mixtureDensity p X (N v) y)) _ u at h
  convert h using 1
  unfold entropyKernel
  simp only [Pi.neg_apply]
  field_simp [hn]
  ring

theorem fisher_apply_comm (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n)
    (i j : Fin n) : fisher p X H i j = fisher p X H j i := by
  unfold fisher
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

/-- Integration by parts turns twice the entropy derivative into the Fisher trace. -/
theorem integral_entropyKernel_eq_trace (p : Ω → ℝ) (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (B : CovMatrix n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hg : ∀ i, Integrable (fun y => pdfGrad p X H y i))
    (hh : ∀ i j, Integrable (fun y => pdfHessian p X H y i j))
    (hgl : ∀ j, Integrable (fun y => pdfGrad p X H y j *
      Real.log (mixtureDensity p X H y)))
    (hhl : ∀ i j, Integrable (fun y => pdfHessian p X H y i j *
      Real.log (mixtureDensity p X H y)))
    (hgg : ∀ i j, Integrable (fun y => pdfGrad p X H y i * pdfGrad p X H y j /
      mixtureDensity p X H y)) :
    2 * (∫ y, entropyKernel p X H B y) = (fisher p X H * B).trace := by
  let term (i j : Fin n) (y : Space n) :=
    -(B i j / 2) * (pdfHessian p X H y i j * Real.log (mixtureDensity p X H y) +
      pdfHessian p X H y i j)
  have hi (i j : Fin n) : Integrable (term i j) :=
    ((hhl i j).add (hh i j)).const_mul _
  have he : entropyKernel p X H B = fun y => ∑ i, ∑ j, term i j y := by
    funext y
    unfold entropyKernel heatKernel
    simp only [Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [term]
    ring
  have hj (i j : Fin n) : (∫ y, term i j y) = B i j * fisher p X H i j / 2 := by
    dsimp [term]
    rw [integral_const_mul, integral_add (hhl i j) (hh i j),
      integral_pdfHessian_mul_log p X hH hp hp1 i j (hgl j) (hhl i j) (hgg i j),
      integral_pdfHessian_eq_zero p X hH i j (hg j) (hh i j)]
    ring
  rw [he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm (f := fun i j => fisher p X H i j * B j i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hj, fisher_apply_comm p X H j i]
  ring

/-- Dominated differentiation of entropy, retaining the integral derivative. -/
theorem hasDerivAt_h0_integral_of_domination (p : Ω → ℝ) (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {N B : ℝ → CovMatrix n} {u : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 u)
    (hN : ∀ v ∈ s, HasDerivAt N (B v) v)
    (hpos : ∀ v ∈ s, (N v).PosDef)
    (hFmeas : ∀ᶠ v in 𝓝 u, AEStronglyMeasurable
      (fun y => mixtureDensity p X (N v) y * -Real.log (mixtureDensity p X (N v) y)) volume)
    (hFint : Integrable (fun y => mixtureDensity p X (N u) y *
      -Real.log (mixtureDensity p X (N u) y)))
    (hdmeas : AEStronglyMeasurable (entropyKernel p X (N u) (B u)) volume)
    {bound : Space n → ℝ}
    (hbound : ∀ᵐ y, ∀ v ∈ s, ‖entropyKernel p X (N v) (B v) y‖ ≤ bound y)
    (hbint : Integrable bound) :
    HasDerivAt (fun v => h0 (mixtureDensity p X (N v)))
      (2 * ∫ y, entropyKernel p X (N u) (B u) y) u := by
  have hdiff : ∀ᵐ y : Space n, ∀ v ∈ s,
      HasDerivAt (fun w => mixtureDensity p X (N w) y *
        -Real.log (mixtureDensity p X (N w) y))
        (entropyKernel p X (N v) (B v) y) v :=
    Eventually.of_forall fun y v hv =>
      hasDerivAt_entropyIntegrand p X hp hp1 (hN v hv) (hpos v hv) y
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v y => mixtureDensity p X (N v) y * -Real.log (mixtureDensity p X (N v) y))
    (F' := fun v y => entropyKernel p X (N v) (B v) y)
    (μ := (volume : Measure (Space n))) hs hFmeas hFint hdmeas hbound hbint hdiff
  simpa only [h0] using (hd.2.const_mul 2).sub_const
    ((n : ℝ) * Real.log (2 * Real.pi * Real.exp 1))

/-- De Bruijn's identity for a finite Gaussian mixture under explicit domination
and integrability assumptions. -/
theorem hasDerivAt_h0_of_domination (p : Ω → ℝ) (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {N B : ℝ → CovMatrix n} {u : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 u)
    (hN : ∀ v ∈ s, HasDerivAt N (B v) v)
    (hpos : ∀ v ∈ s, (N v).PosDef)
    (hFmeas : ∀ᶠ v in 𝓝 u, AEStronglyMeasurable
      (fun y => mixtureDensity p X (N v) y * -Real.log (mixtureDensity p X (N v) y)) volume)
    (hFint : Integrable (fun y => mixtureDensity p X (N u) y *
      -Real.log (mixtureDensity p X (N u) y)))
    (hdmeas : AEStronglyMeasurable (entropyKernel p X (N u) (B u)) volume)
    {bound : Space n → ℝ}
    (hbound : ∀ᵐ y, ∀ v ∈ s, ‖entropyKernel p X (N v) (B v) y‖ ≤ bound y)
    (hbint : Integrable bound)
    (hg : ∀ i, Integrable (fun y => pdfGrad p X (N u) y i))
    (hh : ∀ i j, Integrable (fun y => pdfHessian p X (N u) y i j))
    (hgl : ∀ j, Integrable (fun y => pdfGrad p X (N u) y j *
      Real.log (mixtureDensity p X (N u) y)))
    (hhl : ∀ i j, Integrable (fun y => pdfHessian p X (N u) y i j *
      Real.log (mixtureDensity p X (N u) y)))
    (hgg : ∀ i j, Integrable (fun y => pdfGrad p X (N u) y i * pdfGrad p X (N u) y j /
      mixtureDensity p X (N u) y)) :
    HasDerivAt (fun v => h0 (mixtureDensity p X (N v)))
      ((fisher p X (N u) * B u).trace) u := by
  rw [← integral_entropyKernel_eq_trace p X (hpos u (mem_of_mem_nhds hs)) (B u)
    hp hp1 hg hh hgl hhl hgg]
  exact hasDerivAt_h0_integral_of_domination p X hp hp1 hs hN hpos hFmeas hFint
    hdmeas hbound hbint

end Networks.HeatFlow
