import Letters.InformationDerivative
import Letters.OutputDivergence
import Letters.Sender
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The Gaussian probe at precision `u` observes `√u • z + G`, where
`z` has a finite alphabet and `G` is independent standard Gaussian noise. -/

noncomputable section

namespace Capacity.Probe

open MeasureTheory ProbabilityTheory InformationTheory Finset
open Letters Letters.Entropy Letters.InformationDerivative
open scoped ENNReal RealInnerProductSpace Interval

variable {ι : Type} {E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : Law ι) (z : ι → E)

/-- The expectation of the squared norm of the posterior mean of `a`. -/
def meanEnergy (a : ι → E) (u : ℝ) :=
  ∫ y, ‖mean p (Real.sqrt u • z) y a‖ ^ 2 ∂output p (Real.sqrt u • z)

/-- The expectation of the input energy. -/
def energy (a : ι → E) := ∑ i, p.prob i * ‖a i‖ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem variance_split (w a : ι → E) (y : E) :
    variance p w a y + ‖mean p w y a‖ ^ 2 = ∑ i, post p w y i * ‖a i‖ ^ 2 := by
  let m := mean p w y a
  change (∑ i, post p w y i * ‖a i - m‖ ^ 2) + ‖m‖ ^ 2 = _
  have hi : (∑ i, post p w y i * ⟪a i, m⟫) = ‖m‖ ^ 2 := by
    simp only [← real_inner_smul_left, ← sum_inner]
    exact real_inner_self_eq_norm_sq m
  have hc : (∑ i, post p w y i * (2 * ⟪a i, m⟫)) = 2 * ‖m‖ ^ 2 := by
    simp_rw [mul_left_comm (post p w y _) 2]
    rw [← Finset.mul_sum, hi]
  simp only [norm_sub_sq_real, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [hc, ← sum_mul, post_sum, one_mul]
  ring

private theorem energy_density (w a : ι → E) :
    Integrable (fun y => pdf p w y * ∑ i, post p w y i * ‖a i‖ ^ 2) ∧
      (∫ y, pdf p w y * ∑ i, post p w y i * ‖a i‖ ^ 2) = energy p a := by
  have he : (fun y => pdf p w y * ∑ i, post p w y i * ‖a i‖ ^ 2) =
      fun y => ∑ i, atom p w i y * ‖a i‖ ^ 2 := by
    funext y
    simp only [mul_sum, ← mul_assoc, pdf_post]
  rw [he]
  have hi (i : ι) : Integrable (fun y => atom p w i y * ‖a i‖ ^ 2) :=
    (integrable_atom p w i).mul_const _
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_mul_const, integral_atom, energy]

private theorem meanEnergy_split {u : ℝ} (hu : 0 < u) :
    Integrable (fun y => ‖mean p (Real.sqrt u • z) y z‖ ^ 2)
        (output p (Real.sqrt u • z)) ∧
    (∫ y, variance p (Real.sqrt u • z) z y ∂output p (Real.sqrt u • z)) +
        meanEnergy p z z u = energy p z := by
  let w := Real.sqrt u • z
  have hv := (orthogonal_derivative p z 0 (by simp) hu).1
  simp only [add_zero] at hv
  obtain ⟨hi, hI⟩ := energy_density p w z
  have hs : (fun y => pdf p w y * ‖mean p w y z‖ ^ 2) =
      fun y => pdf p w y * (∑ i, post p w y i * ‖z i‖ ^ 2) -
        pdf p w y * variance p w z y := by
    funext y
    rw [← variance_split p w z y, mul_add]
    ring
  have hv' := (integrable_output p w _).mp hv
  refine ⟨?_, ?_⟩
  · rw [integrable_output]
    change Integrable (fun y => pdf p w y * ‖mean p w y z‖ ^ 2) _
    rw [hs]
    exact hi.sub hv'
  · unfold meanEnergy
    change (∫ y, variance p w z y ∂output p w) +
      (∫ y, ‖mean p w y z‖ ^ 2 ∂output p w) = _
    rw [integral_output, integral_output, hs, integral_sub hi hv', hI]
    ring

private theorem meanEnergy_nonneg (u : ℝ) : 0 ≤ meanEnergy p z z u :=
  integral_nonneg (fun _ => sq_nonneg _)

private theorem meanEnergy_le {u : ℝ} (hu : 0 < u) : meanEnergy p z z u ≤ energy p z := by
  have h : 0 ≤ ∫ y, variance p (Real.sqrt u • z) z y ∂output p (Real.sqrt u • z) :=
    integral_nonneg fun y => sum_nonneg fun i _ =>
      mul_nonneg (post_nonneg _ _ _ _) (sq_nonneg _)
  linarith [(meanEnergy_split p z hu).2]

private def deficit (u : ℝ) : ℝ := u * energy p z - 2 * information p z u

private theorem deficit_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deficit p z) (meanEnergy p z z u) u := by
  have hd := (orthogonal_derivative p z 0 (by simp) hu).2
  simp only [add_zero] at hd
  have hI := hd.sub_const (entropy p (0 : ι → E))
  have he : 1 * energy p z -
      2 * ((∫ y, variance p (Real.sqrt u • z) z y ∂output p (Real.sqrt u • z)) / 2) =
      meanEnergy p z z u := by linarith [(meanEnergy_split p z hu).2]
  have hD := ((hasDerivAt_id u).mul_const (energy p z)).sub (hI.const_mul 2)
  rw [he] at hD
  exact hD

private theorem deficit_zero : deficit p z 0 = 0 := by
  simp [deficit, information]

private theorem deficit_continuous : Continuous (deficit p z) := by
  unfold deficit information
  have h := (differentiable_entropy (E := E) p).continuous
  exact (continuous_id.mul continuous_const).sub
    (continuous_const.mul ((h.comp (Real.continuous_sqrt.smul continuous_const)).sub continuous_const))

theorem meanEnergy_intervalIntegrable {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (meanEnergy p z z) volume 0 u := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu]
  have he : deriv (deficit p z) =ᵐ[volume.restrict (Set.Ioo 0 u)] meanEnergy p z z :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ fun _ hv => (deficit_deriv p z hv.1).deriv)
  refine (integrable_const (energy p z)).mono' ?_ ?_
  · exact (measurable_deriv _).aestronglyMeasurable.congr he
  · apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact ae_of_all _ fun v hv => by
      rw [Real.norm_of_nonneg (meanEnergy_nonneg p z v)]
      exact meanEnergy_le p z hv.1

theorem integral_meanEnergy {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in 0..u, meanEnergy p z z v) = u * energy p z - 2 * information p z u := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (deficit_continuous p z).continuousOn (fun _ hv => deficit_deriv p z hv.1)
    (meanEnergy_intervalIntegrable p z hu), deficit_zero, sub_zero, deficit]

section Output

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem atom_eq_gaussian (w : ι → E) (i : ι) (y : E) :
    atom p w i y = p.prob i * GaussianList.pdf 1 (y - w i) := by
  change (p.prob i / (Real.pi / (2 : ℝ)⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
    Real.exp (-(2 * 1)⁻¹ * ‖y - w i‖ ^ 2) =
      p.prob i * (Real.exp (-‖y - w i‖ ^ 2 / (2 * 1)) / GaussianList.mass E 1)
  rw [show -(2 * 1 : ℝ)⁻¹ * ‖y - w i‖ ^ 2 = -‖y - w i‖ ^ 2 / (2 * 1) by ring,
    show Real.pi / (2 : ℝ)⁻¹ = 2 * Real.pi * 1 by ring]
  unfold GaussianList.mass
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem density_eq (w : ι → E) : Smoothed.density p.dist w = pdf p w := by
  funext y
  rw [Smoothed.density, p.integral_dist]
  change (∑ i, p.prob i * GaussianList.pdf 1 (y - w i)) = ∑ i, atom p w i y
  simp only [atom_eq_gaussian p w]

theorem output_eq (w : ι → E) :
    output p w = (p.dist.prod (stdGaussian E)).map (fun q => w q.1 + q.2) := by
  rw [Smoothed.observation_law (measurable_of_finite w), density_eq p w]
  rfl

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem output_zero : output p (0 : ι → E) = stdGaussian E := by
  rw [← GaussianList.gaussian_one]
  have he (y : E) : pdf p (0 : ι → E) y = GaussianList.pdf 1 y := by
    change (∑ i, atom p (0 : ι → E) i y) = _
    simp only [atom_eq_gaussian, Pi.zero_apply, sub_zero, ← sum_mul, p.total, one_mul]
  rw [output, GaussianList.gaussian, funext he]

private theorem output_second (w : ι → E) :
    (∫ y, ‖y‖ ^ 2 ∂output p w) = energy p w + (Module.finrank ℝ E : ℝ) := by
  have hw : Measurable w := measurable_of_finite w
  have hn : Integrable (fun y : E => ‖y‖ ^ 2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  have ho : Measurable (fun q : ι × E => w q.1 + q.2) :=
    (hw.comp measurable_fst).add measurable_snd
  have hwi : Integrable (fun i => ‖w i‖ ^ 2) p.dist := Integrable.of_finite
  have hwp := (memLp_two_iff_integrable_sq_norm
    (hw.comp measurable_fst).aestronglyMeasurable).mpr (hwi.comp_fst (stdGaussian E))
  have hnp := (memLp_two_iff_integrable_sq_norm measurable_snd.aestronglyMeasurable).mpr
    (hn.comp_snd p.dist)
  have hi := (memLp_two_iff_integrable_sq_norm ho.aestronglyMeasurable).mp (hwp.add hnp)
  rw [output_eq, integral_map ho.aemeasurable (by fun_prop), integral_prod _ hi]
  have he (i : ι) : (∫ y, ‖w i + y‖ ^ 2 ∂stdGaussian E) =
      ‖w i‖ ^ 2 + (Module.finrank ℝ E : ℝ) := by
    have hc : Integrable (fun y : E => ⟪w i, y⟫) (stdGaussian E) :=
      (innerSL ℝ (w i)).integrable_comp (by
        exact IsGaussian.memLp_two_id.integrable (by norm_num))
    simp_rw [norm_add_sq_real]
    rw [integral_add ((integrable_const (‖w i‖ ^ 2)).fun_add (hc.const_mul 2)) hn,
      integral_add (integrable_const (‖w i‖ ^ 2)) (hc.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul, MarkFisher.second]
    let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have h := (innerSL ℝ (w i)).integral_comp_comm (μ := stdGaussian E) (φ := id)
      (IsGaussian.memLp_two_id.integrable (by norm_num))
    simp only [id_eq, innerSL_apply_apply, integral_id_stdGaussian, inner_zero_right] at h
    rw [h, mul_zero, add_zero]
  simp_rw [he]
  rw [p.integral_dist]
  simp only [smul_eq_mul, mul_add, sum_add_distrib, ← sum_mul, p.total, one_mul, energy]

private theorem kl_energy (w : ι → E) :
    klDiv (output p w) (stdGaussian E) ≠ ∞ ∧
      2 * (klDiv (output p w) (stdGaussian E)).toReal =
        energy p w - 2 * (entropy p w - entropy p (0 : ι → E)) := by
  have h (x : ι → E) := OutputDivergence.divergence (μ := p.dist)
    (measurable_of_finite x) (show Integrable (fun i => ‖x i‖ ^ 2) p.dist from
      Integrable.of_finite) one_pos
  have hc (x : ι → E) : Smoothed.entropy p.dist x = entropy p x := by
    unfold Smoothed.entropy entropy loss
    rw [density_eq p x]
  have hd (x : ι → E) :
      klDiv (output p x) (stdGaussian E) ≠ ∞ ∧
        (klDiv (output p x) (stdGaussian E)).toReal =
          (energy p x + (Module.finrank ℝ E : ℝ)) / 2 +
            (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi) - entropy p x := by
    have hx := h x
    dsimp only at hx
    simpa only [← output_eq p x, GaussianList.gaussian_one, output_second p x,
      mul_one, hc x] using hx
  have h0 := (hd 0).2
  rw [output_zero p, klDiv_self] at h0
  simp only [energy, Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, sum_const_zero, zero_add, ENNReal.toReal_zero] at h0
  exact ⟨(hd w).1, by linarith [(hd w).2]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem energy_scale (u : ℝ) (hu : 0 ≤ u) :
    energy p (Real.sqrt u • z) = u * energy p z := by
  simp only [energy, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt hu, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The information in the probe is at most half the received signal energy. -/
theorem information_le (u : ℝ) (hu : 0 ≤ u) :
    2 * information p z u ≤ u * energy p z := by
  have he := (kl_energy p (Real.sqrt u • z)).2
  rw [energy_scale p z u hu] at he
  have hn := ENNReal.toReal_nonneg (a := klDiv (output p (Real.sqrt u • z)) (stdGaussian E))
  unfold information
  linarith

/-- Twice the output divergence from independent standard Gaussian noise is
the integrated posterior mean energy. It is finite even at precision zero. -/
theorem weak_divergence_identity {u : ℝ} (hu : 0 ≤ u) :
    klDiv (output p (Real.sqrt u • z)) (stdGaussian E) ≠ ∞ ∧
      2 * (klDiv (output p (Real.sqrt u • z)) (stdGaussian E)).toReal =
        ∫ v in 0..u, meanEnergy p z z v := by
  obtain ⟨hf, he⟩ := kl_energy p (Real.sqrt u • z)
  refine ⟨hf, ?_⟩
  rw [he, integral_meanEnergy p z hu, energy_scale p z u hu, information]

/-- An affine posterior-mean bound on the precision interval gives the
quadratic divergence estimate in the paper. -/
theorem weak_divergence_le {u A B : ℝ} (hu : 0 ≤ u)
    (hmean : ∀ v ∈ Set.Ioo 0 u, meanEnergy p z z v ≤ A + B * v) :
    2 * (klDiv (output p (Real.sqrt u • z)) (stdGaussian E)).toReal
      ≤ A * u + B * u ^ 2 / 2 := by
  rw [(weak_divergence_identity p z hu).2]
  have hc : Continuous (fun v : ℝ => A + B * v) := by fun_prop
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hu
    (meanEnergy_intervalIntegrable p z hu) (hc.intervalIntegrable _ _) hmean).trans_eq ?_
  have hi : Continuous (fun v : ℝ => B * v) := by fun_prop
  rw [intervalIntegral.integral_add (f := fun _ => A) (g := fun v => B * v)
      (continuous_const.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id]
  ring

end Output

end Capacity.Probe
