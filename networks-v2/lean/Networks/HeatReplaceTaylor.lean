import Networks.HeatFlowData
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Taylor's upper bound for the negative log of a finite Gaussian mixture. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory
open scoped BigOperators

namespace Networks.HeatReplace

open Heat HeatFlow

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

private theorem gaussianDensity_add {H : CovMatrix n} (hH : H.PosDef) (x d : Space n) :
    gaussianDensity H (x + d) = gaussianDensity H x * Real.exp
      (-(∑ i, d i * componentScore H x i) - quadratic H⁻¹ d / 2) := by
  have hsymm := hH.isHermitian.inv.isSymm
  have hquad : quadratic H⁻¹ (x + d) = quadratic H⁻¹ x + quadratic H⁻¹ d +
      2 * ∑ i, d i * componentScore H x i := by
    change ((fun i => x i) + (fun i => d i)) ⬝ᵥ
      (H⁻¹ *ᵥ ((fun i => x i) + (fun i => d i))) = _
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    rw [hsymm.dotProduct_mulVec_comm (x := fun i => x i) (y := fun i => d i)]
    change quadratic H⁻¹ x + (∑ i, d i * componentScore H x i) +
      ((∑ i, d i * componentScore H x i) + quadratic H⁻¹ d) = _
    ring
  unfold gaussianDensity
  rw [mul_assoc, ← Real.exp_add, hquad]
  congr 2
  ring

/-- Upper Taylor bound for displacing an observation from the reference mixture.
The normalized component densities at `y` are the weights in Jensen's inequality. -/
theorem neg_log_mixture_shift_le {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (y d : Space n) :
    -Real.log (mixtureDensity p X H (y + d)) + Real.log (mixtureDensity p X H y) ≤
      (∑ i, d i * score p X H y i) + quadratic H⁻¹ d / 2 := by
  let w (ω : Ω) := p ω * gaussianDensity H (y - X ω) / mixtureDensity p X H y
  let a (ω : Ω) := -(∑ i, d i * componentScore H (y - X ω) i) - quadratic H⁻¹ d / 2
  have hy := mixtureDensity_pos X hH hp hp1 y
  have hyd := mixtureDensity_pos X hH hp hp1 (y + d)
  have hw (ω : Ω) : 0 ≤ w ω :=
    div_nonneg (mul_nonneg (hp ω) (gaussianDensity_pos hH _).le) hy.le
  have hw1 : ∑ ω, w ω = 1 := by
    rw [show (∑ ω, w ω) = mixtureDensity p X H y / mixtureDensity p X H y from
      (Finset.sum_div ..).symm, div_self hy.ne']
  have hratio : (∑ ω, w ω * Real.exp (a ω)) =
      mixtureDensity p X H (y + d) / mixtureDensity p X H y := by
    rw [mixtureDensity, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    rw [show y + d - X ω = (y - X ω) + d by abel, gaussianDensity_add hH]
    unfold w a
    ring
  have hsum (i : Fin n) : (∑ ω, w ω * componentScore H (y - X ω) i) = score p X H y i := by
    simp only [score, pdfGrad, neg_neg, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    unfold w
    ring
  have hmean : (∑ ω, w ω * a ω) =
      -(∑ i, d i * score p X H y i) - quadratic H⁻¹ d / 2 := by
    simp only [a, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [← Finset.sum_mul, hw1, one_mul]
    congr 2
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [show ∀ ω, w ω * (d i * componentScore H (y - X ω) i) =
        d i * (w ω * componentScore H (y - X ω) i) from fun ω => mul_left_comm _ _ _,
      ← Finset.mul_sum, hsum]
  have hj : Real.exp (∑ ω, w ω * a ω) ≤ ∑ ω, w ω * Real.exp (a ω) := by
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
      (t := Finset.univ) (p := a) (fun ω _ => hw ω) hw1 (fun _ _ => Set.mem_univ _)
  rw [hratio] at hj
  have hlog := (Real.le_log_iff_exp_le (div_pos hyd hy)).mpr hj
  rw [hmean, Real.log_div hyd.ne' hy.ne'] at hlog
  linarith

end Networks.HeatReplace
