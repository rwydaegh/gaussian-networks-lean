import Networks.HeatCovariance
import Networks.HeatPosteriorTilt

/-! Pairwise cross terms under the posterior maximal-correlation bound. -/

noncomputable section

open scoped BigOperators Classical
open Finset
open Networks.Posterior Networks.LupinPosterior Networks.HeatPosterior

namespace Networks.Heat

variable {Ω U W : Type*} [Fintype Ω] [Fintype U] [Fintype W]

omit [Fintype W] in
private theorem right_joint_mass (p : Ω → ℝ) (g : Ω → U) (h : Ω → W) :
    binaryRightMarginal (joint p g h) = marginal h p := by
  funext z
  unfold binaryRightMarginal joint marginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hz : h ω = z <;> simp [hz]

omit [Fintype W] in
private theorem mean_mul_mass (q : U → W → ℝ) (hq : ∀ y z, 0 ≤ q y z)
    (f : U → ℝ) (z : W) :
    binaryRightMarginal q z * binaryConditionalMean q f z = ∑ y, q y z * f y := by
  unfold binaryConditionalMean binaryAverage
  by_cases hz : binaryRightMarginal q z = 0
  · have hy := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hq y z).mp hz
    simp [hz, hy]
  · field_simp [hz]

private theorem conditional_cross (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (g : Ω → U) (h : Ω → W) (f : U → ℝ) (k : W → ℝ) :
    (∑ z, marginal h p z * (binaryConditionalMean (joint p g h) f z * k z)) =
      ∑ ω, p ω * (f (g ω) * k (h ω)) := by
  have hm := marginal_sum_mul p (fun ω => (g ω, h ω)) (fun a => f a.1 * k a.2)
  rw [Fintype.sum_prod_type] at hm
  change (∑ y, ∑ z, joint p g h y z * (f y * k z)) = _ at hm
  rw [← hm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← right_joint_mass p g h, ← mul_assoc,
    mean_mul_mass (joint p g h) (fun y z => marginal_nonneg hp _ _) f z, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Weighted Cauchy–Schwarz in its squared form, including zero weights. -/
private theorem weighted_cauchy {ι : Type*} [Fintype ι] (p f g : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * (f i * g i)) ^ 2 ≤
      (∑ i, p i * f i ^ 2) * ∑ i, p i * g i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p i) * f i) (fun i => Real.sqrt (p i) * g i)
  have hc (i : ι) : (Real.sqrt (p i) * f i) * (Real.sqrt (p i) * g i) =
      p i * (f i * g i) := by
    calc
      _ = Real.sqrt (p i) ^ 2 * (f i * g i) := by ring
      _ = _ := by rw [Real.sq_sqrt (hp i)]
  simpa only [hc, mul_pow, Real.sq_sqrt (hp _)] using h

/-- A centered function of the selected word has a small cross term with every
function of the remaining words. -/
theorem smallCorrelation_cross {p : Ω → ℝ} {σ : ℝ} (hp : ∀ ω, 0 ≤ p ω) (hσ : 0 ≤ σ)
    (g : Ω → U) (h : Ω → W) (hc : SmallCorrelation σ p g h) (f : U → ℝ) (k : W → ℝ)
    (hf : ∑ ω, p ω * f (g ω) = 0) :
    |∑ ω, p ω * (f (g ω) * k (h ω))| ≤
      σ / 2 * ((∑ ω, p ω * f (g ω) ^ 2) + ∑ ω, p ω * k (h ω) ^ 2) := by
  have hcenter : binaryAverage (marginal g p) f = 0 := by
    rw [binaryAverage, marginal_sum_mul, hf]
  have hcontr := hc f hcenter
  simp only [binaryAverage, marginal_sum_mul p g (fun y => f y ^ 2)] at hcontr
  have hcauchy := weighted_cauchy (marginal h p)
    (binaryConditionalMean (joint p g h) f) k (marginal_nonneg hp h)
  rw [conditional_cross p hp g h f k, marginal_sum_mul p h (fun z => k z ^ 2)] at hcauchy
  let a := ∑ ω, p ω * f (g ω) ^ 2
  let b := ∑ ω, p ω * k (h ω) ^ 2
  have ha : 0 ≤ a := Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  have hb : 0 ≤ b := Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  change |∑ ω, p ω * (f (g ω) * k (h ω))| ≤ σ / 2 * (a + b)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (div_nonneg hσ (by norm_num)) (add_nonneg ha hb))).mp
  rw [sq_abs]
  calc
    _ ≤ (σ ^ 2 * a) * b := hcauchy.trans (mul_le_mul_of_nonneg_right hcontr hb)
    _ ≤ (σ / 2 * (a + b)) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg σ) (sq_nonneg (a - b))]

open Letters.Channel

/-- Two projections onto the same direction obey the cross term estimate
when their underlying words factor through the two observations. -/
theorem smallCorrelation_component_cross {n : ℕ} {p : Ω → ℝ} {σ : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω = 1) (hσ : 0 ≤ σ)
    (observe : Ω → U) (rest : Ω → W) (hc : SmallCorrelation σ p observe rest)
    (X : U → Space n) (Y : W → Space n) (x : Fin n → ℝ) :
    let f := fun ω => component x (center p (X ∘ observe) ω)
    let k := fun ω => component x (center p (Y ∘ rest) ω)
    |∑ ω, p ω * (f ω * k ω)| ≤
      σ / 2 * ((∑ ω, p ω * f ω ^ 2) + ∑ ω, p ω * k ω ^ 2) := by
  let f := fun y => component x (X y) - ∑ ω, p ω * component x (X (observe ω))
  let k := fun z => component x (Y z) - ∑ ω, p ω * component x (Y (rest ω))
  have hcenter : ∑ ω, p ω * f (observe ω) = 0 := by
    simpa only [component_center, Function.comp_apply, f] using
      component_center_mean p (X ∘ observe) x hnorm
  simpa only [component_center, Function.comp_apply, f, k] using
    smallCorrelation_cross hp hσ observe rest hc f k hcenter

end Networks.Heat
