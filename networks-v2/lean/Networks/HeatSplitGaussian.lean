import Letters.Channel
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
Independent centered Gaussian pieces give the required total noise after
addition and a common scaling. Covariances may be singular.
-/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory ProbabilityTheory Matrix
open Letters.Channel (Space)

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem sum_quadratic (C : ι → Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (x : Space n) :
    (∑ i, (a • x : Space n) ⬝ᵥ C i *ᵥ (a • x : Space n)) =
      x ⬝ᵥ (a ^ 2 • ∑ i, C i) *ᵥ x := by
  change (∑ i, (a • (x : Fin n → ℝ)) ⬝ᵥ C i *ᵥ (a • (x : Fin n → ℝ))) = _
  rw [smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, sq]

/-- The covariance of a scaled sum of independent, centered Gaussian vectors. -/
theorem sum_law (C : ι → Matrix (Fin n) (Fin n) ℝ) (hC : ∀ i, (C i).PosSemidef) (a : ℝ) :
    (Measure.pi fun i => multivariateGaussian (0 : Space n) (C i)).map
      (fun y => a • ∑ i, y i) =
      multivariateGaussian (0 : Space n) (a ^ 2 • ∑ i, C i) := by
  have hsum : (∑ i, C i).PosSemidef := posSemidef_sum _ fun i _ => hC i
  have hm : Measurable (fun y : ι → Space n => ∑ i, y i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_map_smul_comp hm.aemeasurable, charFun_map_sum_pi_eq_prod,
    charFun_multivariateGaussian (hsum.smul (sq_nonneg a))]
  simp only [Finset.prod_apply, charFun_multivariateGaussian (hC _), inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_sum, Finset.sum_neg_distrib,
    ← Finset.sum_div, ← Complex.ofReal_sum, sum_quadratic]

/-- Normalized addition preserves standard Gaussian noise at every positive
number of independent copies. -/
theorem std_sum_law (ι : Type) [Fintype ι] (n : ℕ) (hι : 0 < Fintype.card ι) :
    (Measure.pi fun _ : ι => stdGaussian (Space n)).map
      (fun y => (Real.sqrt (Fintype.card ι))⁻¹ • ∑ i, y i) = stdGaussian (Space n) := by
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hι
  have h := sum_law (fun _ : ι => (1 : Matrix (Fin n) (Fin n) ℝ))
    (fun _ => PosSemidef.one) (Real.sqrt (Fintype.card ι))⁻¹
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne', one_smul] at h
  simpa only [multivariateGaussian_zero_one] using h

end Networks.Heat.Split
