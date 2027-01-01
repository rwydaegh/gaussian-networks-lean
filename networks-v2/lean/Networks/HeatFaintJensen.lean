import Networks.HeatFaintRegression
import Networks.HeatPredictFinite
import Networks.HeatDensityNormalize
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-! A weak Gaussian observation of a word is no more informative about
another word's mean than the word itself. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel MeasureTheory Posterior
open scoped BigOperators Classical

variable {Ω U : Type*} [Fintype Ω] {n : ℕ}

private theorem finite_convex_norm_sq :
    ConvexOn ℝ (Set.univ : Set (Space n)) (fun v => ‖v‖ ^ 2) := by
  exact (convexOn_univ_norm (E := Space n)).pow (fun _ _ => norm_nonneg _) 2

private theorem sum_kernel_meanGiven [Fintype U] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (label : Ω → U) (A : Ω → Space n) (k : U → ℝ) :
    (∑ ω, (p ω * k (label ω)) • A ω) =
      ∑ ω, (p ω * k (label ω)) • meanGiven p label A (label ω) := by
  calc
    _ = ∑ z, k z • (∑ ω, if label ω = z then p ω • A ω else 0) := by
      simp only [Finset.smul_sum, smul_ite, smul_zero, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      simp [mul_comm]
    _ = ∑ z, k z • (marginal label p z • meanGiven p label A z) := by
      simp only [marginal_smul_meanGiven hp]
    _ = _ := by
      simp only [marginal, Finset.sum_smul, ite_smul, zero_smul, Finset.smul_sum,
        smul_ite, smul_zero, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      simp [mul_comm]

/-- If the noisy observation sees a function of the label, its posterior
mean agrees with the posterior mean of the label's conditional mean. -/
theorem faintPosteriorMean_meanGiven [Fintype U] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (label : Ω → U) (b : U → Space n) (A : Ω → Space n) (s : ℝ) (x : Space n) :
    faintPosteriorMean p (b ∘ label) A s x =
      faintPosteriorMean p (b ∘ label) (fun ω => meanGiven p label A (label ω)) s x := by
  simp only [faintPosteriorMean, faintPosteriorWeight, div_eq_inv_mul, ← smul_smul,
    ← Finset.smul_sum, Function.comp_apply]
  simp only [smul_smul, smul_eq_mul]
  rw [sum_kernel_meanGiven hp label A (fun z => gaussianDensity 1 (x - Real.sqrt s • b z))]

/-- Squared posterior mean under a weak observation, bounded by the
second moment of the original finite conditional mean. -/
theorem faintPosteriorMean_sq_le [Fintype U] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (label : Ω → U) (b : U → Space n) (A : Ω → Space n) (s : ℝ) :
    Integrable (fun x => mixtureDensity p (fun ω => Real.sqrt s • b (label ω)) 1 x *
      ‖faintPosteriorMean p (b ∘ label) A s x‖ ^ 2) ∧
    (∫ x, mixtureDensity p (fun ω => Real.sqrt s • b (label ω)) 1 x *
      ‖faintPosteriorMean p (b ∘ label) A s x‖ ^ 2) ≤
        weightedL2 p (fun ω => meanGiven p label A (label ω)) ^ 2 := by
  let B : Ω → Space n := b ∘ label
  let m : Ω → Space n := fun ω => meanGiven p label A (label ω)
  let f := mixtureDensity p (fun ω => Real.sqrt s • B ω) 1
  let v : Space n → ℝ := fun x => f x * ‖faintPosteriorMean p B A s x‖ ^ 2
  let g : Space n → ℝ := fun x => ∑ ω,
    (p ω * ‖m ω‖ ^ 2) * gaussianDensity 1 (x - Real.sqrt s • B ω)
  have hpos : ∀ x, 0 < f x := mixtureDensity_pos _ Matrix.PosDef.one hp hp1
  have hv : ∀ x, 0 ≤ v x := fun x => mul_nonneg (hpos x).le (sq_nonneg _)
  have hpoint : v ≤ g := by
    intro x
    have hj := (finite_convex_norm_sq (n := n)).map_sum_le
      (t := Finset.univ) (p := m) (fun ω _ => faintPosteriorWeight_nonneg hp B s x ω)
      (faintPosteriorWeight_sum hp hp1 B s x) (fun _ _ => Set.mem_univ _)
    change ‖faintPosteriorMean p B m s x‖ ^ 2 ≤
      ∑ ω, faintPosteriorWeight p B s x ω * ‖m ω‖ ^ 2 at hj
    change f x * ‖faintPosteriorMean p (b ∘ label) A s x‖ ^ 2 ≤ _
    rw [faintPosteriorMean_meanGiven hp label b A]
    refine (mul_le_mul_of_nonneg_left hj (hpos x).le).trans_eq ?_
    unfold g
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    change f x * (p ω * gaussianDensity 1 (x - Real.sqrt s • B ω) / f x * ‖m ω‖ ^ 2) = _
    field_simp [(hpos x).ne']
    <;> ring
  have hi : ∀ ω : Ω, ω ∈ Finset.univ → Integrable (fun x =>
      (p ω * ‖m ω‖ ^ 2) * gaussianDensity 1 (x - Real.sqrt s • B ω)) :=
    fun ω _ => (gaussianDensity_integrable Matrix.PosDef.one _).const_mul _
  have hg : Integrable g := integrable_finsetSum _ hi
  have hc (z : Space n) : Continuous (fun x => gaussianDensity 1 (x - z)) := by
    unfold gaussianDensity quadratic Matrix.mulVec dotProduct
    fun_prop
  have hf : Continuous f := by
    unfold f mixtureDensity
    exact continuous_finsetSum _ (fun ω _ => continuous_const.mul (hc _))
  have hm : AEStronglyMeasurable v := by
    apply Continuous.aestronglyMeasurable
    unfold v
    refine hf.mul ((continuous_finsetSum _ (fun ω _ => ?_)).norm.pow 2)
    exact ((continuous_const.mul (hc _)).div hf (fun x => (hpos x).ne')).smul continuous_const
  have hvi := hg.mono' hm (ae_of_all _ fun x => (Real.norm_of_nonneg (hv x)).symm ▸ hpoint x)
  refine ⟨hvi, (integral_mono hvi hg hpoint).trans_eq ?_⟩
  rw [weightedL2_sq hp]
  unfold g
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul, gaussianDensity_integral Matrix.PosDef.one, mul_one]
  rfl

end Networks.Heat
