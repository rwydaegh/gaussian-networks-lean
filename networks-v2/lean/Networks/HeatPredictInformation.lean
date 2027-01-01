import Networks.HeatPredictFinite
import Networks.HeatTransportMean
import Networks.LupinDiscrete
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Conditional means after transmitting a finite observation through a kernel. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel
open scoped ENNReal BigOperators Classical ProbabilityTheory

namespace Networks.Heat

open Posterior HeatPosterior

section Kernel

variable {U E : Type*} [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace E]

private theorem law_bind_eq_mix (q : U → ℝ) (κ : U → Measure E) :
    Kernel.ofFunOfCountable κ ∘ₘ LupinDiscrete.law q = LupinMixture.mix q κ := by
  rw [Measure.comp_eq_sum_of_countable, Measure.sum_fintype]
  simp only [LupinDiscrete.law_apply_singleton]
  rfl

private theorem finite_log_integrable (q : U → ℝ) (f : U → ℝ) :
    Integrable f (LupinDiscrete.law q) := by
  unfold LupinDiscrete.law
  exact integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) (hasSum_fintype _).summable

omit [Fintype U] [MeasurableSingletonClass U] in
private theorem law_ac_of_support {q u : U → ℝ} (h : ∀ a, u a ≤ 0 → q a ≤ 0) :
    LupinDiscrete.law q ≪ LupinDiscrete.law u := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_
  simp only [LupinDiscrete.law, Measure.sum_apply _ hs, smul_apply, smul_eq_mul] at hnull ⊢
  rw [tsum_eq_zero_iff] at hnull ⊢
  intro a
  by_cases ha : a ∈ s
  · have hu : u a ≤ 0 := by
      simpa [Measure.dirac_apply' a hs, ha, ENNReal.ofReal_eq_zero] using hnull a
    simp [Measure.dirac_apply' a hs, ha, ENNReal.ofReal_eq_zero.mpr (h a hu)]
  · simp [Measure.dirac_apply' a hs, ha]

/-- Passing finite weights through a common kernel bounds its output divergence
by the log ratio of the two weight vectors. -/
theorem mixture_toReal_klDiv_le {q u : U → ℝ} (hq : q ∈ simplex U)
    (hu : u ∈ simplex U) (hs : ∀ a, u a = 0 → q a = 0)
    (κ : U → Measure E) [∀ a, IsProbabilityMeasure (κ a)] :
    klDiv (LupinMixture.mix q κ) (LupinMixture.mix u κ) ≠ ∞ ∧
    (klDiv (LupinMixture.mix q κ) (LupinMixture.mix u κ)).toReal ≤
      ∑ a, q a * Real.log (q a / u a) := by
  let : IsProbabilityMeasure (LupinDiscrete.law q) := LupinDiscrete.law_probability hq
  let : IsProbabilityMeasure (LupinDiscrete.law u) := LupinDiscrete.law_probability hu
  let C := Kernel.ofFunOfCountable κ
  let : IsMarkovKernel C := ⟨inferInstanceAs (∀ a, IsProbabilityMeasure (κ a))⟩
  have hac := law_ac_of_support (q := q) (u := u) fun a ha =>
    (hs a (le_antisymm ha (hu.1 a))).le
  have hfinite := klDiv_ne_top hac (finite_log_integrable q _)
  have hle := klDiv_comp_right_le (LupinDiscrete.law q) (LupinDiscrete.law u) C
  rw [show C = Kernel.ofFunOfCountable κ by rfl, law_bind_eq_mix, law_bind_eq_mix] at hle
  refine ⟨ne_top_of_le_ne_top hfinite hle, ?_⟩
  have h := ENNReal.toReal_mono hfinite hle
  rw [LupinDiscrete.toReal_klDiv_eq_sum _ _ hac, LupinDiscrete.mass_law hq.1,
    LupinDiscrete.mass_law hu.1] at h
  exact h

end Kernel

section Finite

variable {Ω U W E : Type*} [Fintype Ω] [Fintype U] [Fintype W]

omit [Fintype W] in
private theorem sum_joint_right (p : Ω → ℝ) (g : Ω → U) (J : Ω → W) (j : W) :
    ∑ a, LupinPosterior.joint p g J a j = marginal J p j := by
  simp only [LupinPosterior.joint, marginal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : J ω = j <;> simp [h]

omit [Fintype U] in
private theorem sum_joint_left (p : Ω → ℝ) (g : Ω → U) (J : Ω → W) (a : U) :
    ∑ j, LupinPosterior.joint p g J a j = marginal g p a := by
  simp only [LupinPosterior.joint, marginal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : g ω = a <;> simp [h]

private theorem joint_mul_log_ratio {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (g : Ω → U) (J : Ω → W) (a : U) (j : W) :
    marginal J p j *
        ((LupinPosterior.joint p g J a j / marginal J p j) *
          Real.log ((LupinPosterior.joint p g J a j / marginal J p j) / marginal g p a)) =
      LupinPosterior.joint p g J a j *
        (Real.log (LupinPosterior.joint p g J a j) - Real.log (marginal J p j) -
          Real.log (marginal g p a)) := by
  let t := LupinPosterior.joint p g J a j
  have ht : 0 ≤ t := marginal_nonneg hp _ _
  by_cases hz : t = 0
  · simp [← show t = LupinPosterior.joint p g J a j by rfl, hz]
  have hu : t ≤ marginal g p a := by
    rw [← sum_joint_left p g J a]
    exact Finset.single_le_sum (f := LupinPosterior.joint p g J a)
      (fun j _ => marginal_nonneg hp _ _) (Finset.mem_univ j)
  have hv : t ≤ marginal J p j := by
    rw [← sum_joint_right p g J j]
    exact Finset.single_le_sum (f := fun b => LupinPosterior.joint p g J b j)
      (fun a _ => marginal_nonneg hp _ _) (Finset.mem_univ a)
  have hu0 := ((lt_of_le_of_ne ht (Ne.symm hz)).trans_le hu).ne'
  have hv0 := ((lt_of_le_of_ne ht (Ne.symm hz)).trans_le hv).ne'
  change _ * ((t / _) * Real.log ((t / _) / _)) = t * _
  rw [Real.log_div (div_ne_zero hz hv0) hu0, Real.log_div hz hv0, ← mul_assoc]
  rw [mul_div_cancel₀ _ hv0]

private theorem sum_posterior_log_ratio {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (g : Ω → U) (J : Ω → W) :
    (∑ j, marginal J p j * ∑ a,
      (LupinPosterior.joint p g J a j / marginal J p j) *
        Real.log ((LupinPosterior.joint p g J a j / marginal J p j) / marginal g p a)) =
      entropy (marginal g p) + entropy (marginal J p) -
        entropy (marginal (fun ω => (g ω, J ω)) p) := by
  simp only [Finset.mul_sum, joint_mul_log_ratio hp, mul_sub, Finset.sum_sub_distrib]
  have hg (j : W) : (∑ a, LupinPosterior.joint p g J a j * Real.log (marginal J p j)) =
      marginal J p j * Real.log (marginal J p j) := by
    rw [← Finset.sum_mul, sum_joint_right]
  simp_rw [hg]
  rw [Finset.sum_comm (f := fun j a => LupinPosterior.joint p g J a j * Real.log (marginal g p a))]
  simp_rw [← Finset.sum_mul, sum_joint_left]
  simp only [entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun j a =>
    LupinPosterior.joint p g J a j * Real.log (LupinPosterior.joint p g J a j))]
  simp only [LupinPosterior.joint]
  ring

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

private theorem integral_mix_id (w : U → ℝ) (hw : ∀ a, 0 ≤ w a)
    (κ : U → Measure E) (hi : ∀ a, Integrable id (κ a)) :
    (∫ x, x ∂LupinMixture.mix w κ) = ∑ a, w a • ∫ x, x ∂κ a := by
  unfold LupinMixture.mix
  rw [integral_finsetSum_measure (f := fun x : E => x)
    (fun a _ => (hi a).smul_measure ENNReal.ofReal_ne_top)]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (hw _)]

omit [Fintype W] [MeasurableSpace E] in
private theorem meanGiven_joint {p : Ω → ℝ} (g : Ω → U) (J : Ω → W) (v : U → E) (j : W) :
    meanGiven p J (v ∘ g) j =
      ∑ a, (LupinPosterior.joint p g J a j / marginal J p j) • v a := by
  simp only [meanGiven, LupinPosterior.joint, div_eq_inv_mul, ← smul_smul,
    marginal, Finset.sum_smul, Finset.smul_sum, Function.comp_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset Ω))]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : J ω = j <;> simp [h]

/-- A centered mean-versus-divergence inequality for a reference law also bounds
the conditional means of its components after observing a finite label. -/
theorem predict_information {p : Ω → ℝ} (hp : p ∈ simplex Ω)
    (g : Ω → U) (J : Ω → W) (κ : U → Measure E) [∀ a, IsProbabilityMeasure (κ a)]
    (hi : ∀ a, Integrable id (κ a)) (ν : Measure E)
    (hν : LupinMixture.mix (marginal g p) κ = ν) (C : ℝ) (hC : 0 ≤ C)
    (hmean : ∀ μ : Measure E, IsProbabilityMeasure μ → Integrable id μ →
      klDiv μ ν ≠ ∞ → ‖∫ x, x ∂μ‖ ^ 2 ≤ C * (klDiv μ ν).toReal) :
    weightedL2 p (fun ω => meanGiven p J (fun η => ∫ x, x ∂κ (g η)) (J ω)) ^ 2 ≤
      C * (entropy (marginal g p) + entropy (marginal J p) -
        entropy (marginal (fun ω => (g ω, J ω)) p)) := by
  let : MeasurableSpace U := ⊤
  let : MeasurableSingletonClass U := ⟨fun _ => trivial⟩
  rw [weightedL2_sq hp.1, ← marginal_sum_mul p J (fun j =>
    ‖meanGiven p J (fun η => ∫ x, x ∂κ (g η)) j‖ ^ 2), ← sum_posterior_log_ratio hp.1,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : marginal J p j = 0
  · simp [hj]
  let q : U → ℝ := fun a => LupinPosterior.joint p g J a j / marginal J p j
  have hq : q ∈ simplex U := by
    refine ⟨fun a => div_nonneg (marginal_nonneg hp.1 _ _) (marginal_nonneg hp.1 _ _), ?_⟩
    change (∑ a, LupinPosterior.joint p g J a j / marginal J p j) = 1
    rw [← Finset.sum_div, sum_joint_right, div_self hj]
  have hu : marginal g p ∈ simplex U :=
    ⟨marginal_nonneg hp.1 g, (marginal_sum p g).trans hp.2⟩
  have hqs (a : U) (ha : marginal g p a = 0) : q a = 0 := by
    rw [← sum_joint_left p g J a] at ha
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (f := LupinPosterior.joint p g J a) (fun j _ => marginal_nonneg hp.1 _ _)).mp
      ha j (Finset.mem_univ j)
    simp [q, hz]
  obtain ⟨hk, hkl⟩ := mixture_toReal_klDiv_le hq hu hqs κ
  rw [hν] at hk hkl
  let μ := LupinMixture.mix q κ
  have hμ : IsProbabilityMeasure μ := LupinMixture.probability_mix q κ hq.1 hq.2
  have hI : Integrable id μ :=
    integrable_finsetSum_measure.mpr (fun a _ => (hi a).smul_measure ENNReal.ofReal_ne_top)
  have hm := (hmean μ hμ hI hk).trans (mul_le_mul_of_nonneg_left hkl hC)
  rw [show (fun η => ∫ x, x ∂κ (g η)) = (fun a => ∫ x, x ∂κ a) ∘ g by rfl,
    meanGiven_joint]
  have hme : (∫ x, x ∂μ) = ∑ a, q a • ∫ x, x ∂κ a := integral_mix_id q hq.1 κ hi
  rw [hme] at hm
  exact (mul_le_mul_of_nonneg_left hm (marginal_nonneg hp.1 J j)).trans_eq (by ring)

end Finite

open scoped Matrix.Norms.L2Operator

/-- Under a centered Gaussian reference, the squared prediction norm is at most
twice the reference covariance bound times the information in the finite labels. -/
theorem predict_gaussian_information {Ω U W : Type*} [Fintype Ω] [Fintype U] [Fintype W]
    {n : ℕ} {p : Ω → ℝ} (hp : p ∈ simplex Ω)
    (g : Ω → U) (J : Ω → W) (κ : U → Measure (Space n))
    [∀ a, IsProbabilityMeasure (κ a)] (hi : ∀ a, Integrable id (κ a))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (hν : LupinMixture.mix (marginal g p) κ = multivariateGaussian 0 H)
    {M : ℝ} (hM : 0 < M) (hbound : ‖H‖ ≤ M) :
    weightedL2 p (fun ω => meanGiven p J (fun η => ∫ x, x ∂κ (g η)) (J ω)) ^ 2 ≤
      2 * M * (entropy (marginal g p) + entropy (marginal J p) -
        entropy (marginal (fun ω => (g ω, J ω)) p)) := by
  apply predict_information hp g J κ hi _ hν (2 * M) (by positivity)
  intro μ hμ hI hk
  let : IsProbabilityMeasure μ := hμ
  simpa only [sub_zero] using
    HeatTransport.gaussian_mean_sq_le_of_opNorm_le hH hM hbound 0 μ hI hk

end Networks.Heat
