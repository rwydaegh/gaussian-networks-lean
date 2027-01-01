import Networks.HeatFlowIntegrable

/-! Fisher information of a finite mixture with one Gaussian covariance. -/

noncomputable section

namespace Networks.HeatFlow

open Letters.Channel Matrix MeasureTheory Heat
open scoped BigOperators MatrixOrder

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The Fisher matrix is the second moment of the mixture score. -/
theorem fisher_posSemidef {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    (fisher p X H).PosSemidef := by
  rw [fisher_eq_crossMoment]
  exact crossMoment_self_posSemidef volume (mixtureDensity p X H) _
    (Filter.Eventually.of_forall fun y => (mixtureDensity_pos X hH hp hp1 y).le)
    (crossIntegrable_score X hH hp hp1)

/-- At each observation the component-score residuals form a weighted Gram matrix. -/
private def residualKernel (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n)
    (y : Space n) : CovMatrix n :=
  ∑ ω, let e := fun i => componentScore H (y - X ω) i - score p X H y i
       (p ω * gaussianDensity H (y - X ω)) • vecMulVec e e

private theorem residualKernel_posSemidef {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (y : Space n) :
    (residualKernel p X H y).PosSemidef := by
  unfold residualKernel
  apply Matrix.posSemidef_sum
  intro ω _
  let e := fun i => componentScore H (y - X ω) i - score p X H y i
  have he : (vecMulVec e e).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star e
  exact he.smul (mul_nonneg (hp ω) (gaussianDensity_pos hH _).le)

private theorem residualKernel_apply {p : Ω → ℝ} (X : Ω → Space n)
    {H : CovMatrix n} (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (y : Space n) (i j : Fin n) :
    residualKernel p X H y i j = pdfHessian p X H y i j +
      mixtureDensity p X H y * H⁻¹ i j - mixtureDensity p X H y * score p X H y i *
        score p X H y j := by
  let w (ω : Ω) := p ω * gaussianDensity H (y - X ω)
  let c (ω : Ω) := componentScore H (y - X ω)
  let s := score p X H y
  have hMass : (∑ ω, w ω) = mixtureDensity p X H y := rfl
  have hMean (k : Fin n) : (∑ ω, w ω * c ω k) = mixtureDensity p X H y * s k := by
    rw [show s k = score p X H y k from rfl, mixtureDensity_mul_score X hH hp hp1]
    simp only [pdfGrad, neg_neg, w, c]
  have hSecond : (∑ ω, w ω * (c ω i * c ω j)) = pdfHessian p X H y i j +
      mixtureDensity p X H y * H⁻¹ i j := by
    change _ = (∑ ω, w ω * (c ω i * c ω j - H⁻¹ i j)) + _
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMass]
    ring
  simp only [residualKernel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  change (∑ ω, w ω * ((c ω i - s i) * (c ω j - s j))) = _
  calc
    _ = ∑ ω, (w ω * (c ω i * c ω j) - w ω * c ω i * s j - w ω * c ω j * s i +
        w ω * (s i * s j)) := Finset.sum_congr rfl fun ω _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hMass, hMean, hSecond]
      change _ = pdfHessian p X H y i j + mixtureDensity p X H y * H⁻¹ i j -
        mixtureDensity p X H y * s i * s j
      ring

/-- Entrywise integration preserves positive semidefiniteness in finite dimension. -/
private theorem posSemidef_integral_entries {K : Space n → CovMatrix n}
    (hK : ∀ y, (K y).PosSemidef) (hi : ∀ i j, Integrable (fun y => K y i j)) :
    Matrix.PosSemidef (fun i j => ∫ y, K y i j) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      simpa only [star_trivial] using (hK y).isHermitian.apply i j
  · intro x
    rw [star_trivial]
    have he : x ⬝ᵥ ((fun i j => ∫ y, K y i j : CovMatrix n) *ᵥ x) =
        ∫ y, x ⬝ᵥ (K y *ᵥ x) := by
      simp only [dotProduct, mulVec]
      rw [integral_finsetSum _ (fun i _ =>
        (integrable_finsetSum _ (fun j _ => (hi i j).mul_const (x j))).const_mul (x i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hi i j).mul_const (x j))]
      congr 1
      exact Finset.sum_congr rfl fun j _ => (integral_mul_const (x j) _).symm
    rw [he]
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun y => by
      simpa only [star_trivial, Pi.zero_apply] using (hK y).dotProduct_mulVec_nonneg x

/-- Averaging over the component label can only decrease the Fisher matrix. -/
theorem fisher_le_inverse {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    fisher p X H ≤ H⁻¹ := by
  apply Matrix.le_iff.mpr
  have hD := mixtureDensity_integrable p X hH
  have hS := crossIntegrable_score X hH hp hp1
  have hHess := integrable_pdfHessian X hH hp hp1
  have hi (i j : Fin n) : Integrable (fun y => residualKernel p X H y i j) := by
    simp only [residualKernel_apply X hH hp hp1]
    exact ((hHess i j).add (hD.mul_const _)).sub (hS i j)
  have he : (fun i j => ∫ y, residualKernel p X H y i j : CovMatrix n) =
      H⁻¹ - fisher p X H := by
    ext i j
    simp only [residualKernel_apply X hH hp hp1, Matrix.sub_apply]
    set a : ℝ := (H⁻¹) i j
    calc
      _ = (∫ y, pdfHessian p X H y i j + mixtureDensity p X H y * a) -
          fisher p X H i j := integral_sub ((hHess i j).add (hD.mul_const a)) (hS i j)
      _ = _ := by
        rw [integral_add (hHess i j) (hD.mul_const a),
          mixture_integral_pdfHessian_eq_zero X hH hp hp1, integral_mul_const,
          mixtureDensity_integral X hH hp hp1, zero_add, one_mul]
  rw [← he]
  exact posSemidef_integral_entries (residualKernel_posSemidef X hH hp) hi

end Networks.HeatFlow
