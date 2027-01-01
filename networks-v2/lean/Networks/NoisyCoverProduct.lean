import Networks.NoisyCoverGaussian

namespace Networks.NoisyCover

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

private theorem lintegral_fin_prod {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Fin n → Measure A) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → A → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → A, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod : Measurable (fun x : Fin (n+1) → A => ∏ i, f i (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp hprod]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    have htail : Measurable (fun x : Fin n → A => ∏ i, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (hf 0).aemeasurable htail.aemeasurable, ih]
    exact fun i => hf i.succ

/-- A product of Radon–Nikodym densities changes every coordinate of the product law. -/
theorem pi_withDensity_product {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Fin n → Measure A) [∀ i, SigmaFinite (μ i)] (d : Fin n → A → ℝ≥0∞)
    [∀ i, SigmaFinite ((μ i).withDensity (d i))] (hd : ∀ i, Measurable (d i)) :
    (Measure.pi μ).withDensity (fun x => ∏ i, d i (x i)) =
      Measure.pi (fun i => (μ i).withDensity (d i)) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_fin_prod _ d hd]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- The finite-dimensional compression likelihood is the exponential of the sum of the
one-letter compression scores. -/
noncomputable def gaussianCompressionBlockDensity {n : ℕ} (v : ℝ≥0)
    (m y z : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i, gaussianCompressionScore v (z i - m i) (z i - y i)))

theorem measurable_gaussianCompressionBlockDensity {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (v : ℝ≥0) {m y z : Ω → Fin n → ℝ}
    (hm : Measurable m) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun ω => gaussianCompressionBlockDensity v (m ω) (y ω) (z ω)) := by
  unfold gaussianCompressionBlockDensity
  refine (Finset.measurable_sum _ fun i _ => measurable_gaussianCompressionScore v ?_ ?_).exp.ennreal_ofReal
  · exact ((measurable_pi_apply i).comp hz).sub ((measurable_pi_apply i).comp hm)
  · exact ((measurable_pi_apply i).comp hz).sub ((measurable_pi_apply i).comp hy)

theorem gaussianReal_pi_withDensity_compressionLikelihood {v : ℝ≥0} (hv : v ≠ 0)
    {n : ℕ} (m y : Fin n → ℝ) :
    (Measure.pi fun i => gaussianReal (m i) v).withDensity (gaussianCompressionBlockDensity v m y) =
      Measure.pi fun i => gaussianReal (y i) 1 := by
  let d (i : Fin n) (z : ℝ) :=
    ENNReal.ofReal (Real.exp (gaussianCompressionScore v (z - m i) (z - y i)))
  have hd i : Measurable (d i) :=
    (measurable_gaussianCompressionScore v (measurable_id.sub_const (m i))
      (measurable_id.sub_const (y i))).exp.ennreal_ofReal
  have ht i : (gaussianReal (m i) v).withDensity (d i) = gaussianReal (y i) 1 :=
    gaussianReal_withDensity_compressionLikelihood hv (m i) (y i)
  let (i : Fin n) : SigmaFinite ((gaussianReal (m i) v).withDensity (d i)) := by
    rw [ht i]
    infer_instance
  have hblock : gaussianCompressionBlockDensity v m y = fun z => ∏ i, d i (z i) := by
    funext z
    rw [gaussianCompressionBlockDensity, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ => (Real.exp_pos _).le
  rw [hblock, pi_withDensity_product _ d hd]
  exact congrArg Measure.pi (funext ht)

/-- Add the actual independent standard Gaussian quantization noise to a fixed observation. -/
theorem gaussianReal_pi_map_add {n : ℕ} (y : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun q i => y i + q i) =
      Measure.pi fun i => gaussianReal (y i) 1 := by
  have hm (i : Fin n) : Measurable (fun q : ℝ => y i + q) :=
    measurable_const.add measurable_id
  rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  congr 1
  funext i
  simpa using gaussianReal_map_const_add (μ := 0) (v := 1) (y i)

end Networks.NoisyCover
