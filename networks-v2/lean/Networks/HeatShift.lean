import Networks.HeatShiftCoupling
import Networks.HeatShiftGaussian
import Networks.HeatShiftKernel

/-! Relative entropy under additional Gaussian smoothing, with a coupled change
of the input and with conditioning on an unchanged observation. -/

noncomputable section

namespace Networks.Heat

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open Letters.Channel (Space)
open scoped ENNReal MatrixOrder

variable {n : ℕ}

/-- The equal-covariance shift cost in nats. The displacement points from the
first marginal of the coupling to the second. -/
def gaussianShiftCost (M : Matrix (Fin n) (Fin n) ℝ) (xy : Space n × Space n) : ℝ :=
  quadratic M⁻¹ (xy.2 - xy.1) / 2

theorem gaussianShiftCost_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (xy : Space n × Space n) : 0 ≤ gaussianShiftCost M xy := by
  apply div_nonneg _ (by norm_num)
  simpa [quadratic] using hM.inv.posSemidef.dotProduct_mulVec_nonneg (fun i => (xy.2 - xy.1) i)

theorem gaussianShiftCost_le {M : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} (hr : 0 < r)
    (hM : r • 1 ≤ M) (xy : Space n × Space n) :
    gaussianShiftCost M xy ≤ ‖xy.2 - xy.1‖ ^ 2 / (2 * r) := by
  have h := div_le_div_of_nonneg_right (quadratic_inv_le_norm_sq_div hr hM (xy.2 - xy.1))
    (by norm_num : (0 : ℝ) ≤ 2)
  simpa [gaussianShiftCost, div_div, mul_comm] using h

theorem gaussianShiftCost_isotropic {r : ℝ} (hr : 0 < r) (xy : Space n × Space n) :
    gaussianShiftCost (r • 1) xy = ‖xy.2 - xy.1‖ ^ 2 / (2 * r) := by
  have hI : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := PosDef.one
  unfold gaussianShiftCost
  rw [← toReal_klDiv_multivariateGaussian_shift (hI.smul hr)]
  rw [klDiv_multivariateGaussian_isotropic_shift hr, ENNReal.toReal_ofReal (by positivity)]

/-- Equation `heat-shift`: after adding independent Gaussian noise, changing an
input along any coupling costs at most its mean squared displacement in the
inverse noise covariance, divided by two. -/
theorem klDiv_gaussianSmooth_shift {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (τ : Measure (Space n × Space n)) (ν : Measure (Space n)) [IsFiniteMeasure τ]
    [IsFiniteMeasure ν] :
    klDiv (gaussianSmooth M τ.snd) (gaussianSmooth M ν) ≤ klDiv τ.fst ν +
      ∫⁻ xy, ENNReal.ofReal (gaussianShiftCost M xy) ∂τ := by
  simpa only [addNoise, gaussianNoiseKernel_apply, gaussianShiftCost,
    klDiv_multivariateGaussian_shift_quadratic hM]
    using klDiv_kernel_coupling_le τ ν (gaussianNoiseKernel M) (gaussianNoiseKernel M)

/-- When the reference is the first marginal, the displacement is the only cost. -/
theorem klDiv_gaussianSmooth_shift_same {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (τ : Measure (Space n × Space n)) [IsFiniteMeasure τ] :
    klDiv (gaussianSmooth M τ.snd) (gaussianSmooth M τ.fst) ≤
      ∫⁻ xy, ENNReal.ofReal (gaussianShiftCost M xy) ∂τ := by
  simpa only [klDiv_self, zero_add] using klDiv_gaussianSmooth_shift hM τ τ.fst

/-- The real-valued form records finiteness of the output divergence explicitly. -/
theorem klDiv_gaussianSmooth_shift_real {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (τ : Measure (Space n × Space n)) (ν : Measure (Space n)) [IsFiniteMeasure τ]
    [IsFiniteMeasure ν] (hν : klDiv τ.fst ν ≠ ∞) (hcost : Integrable (gaussianShiftCost M) τ) :
    klDiv (gaussianSmooth M τ.snd) (gaussianSmooth M ν) ≠ ∞ ∧
      (klDiv (gaussianSmooth M τ.snd) (gaussianSmooth M ν)).toReal ≤
        (klDiv τ.fst ν).toReal + ∫ xy, gaussianShiftCost M xy ∂τ := by
  have hnonneg : 0 ≤ᵐ[τ] gaussianShiftCost M := ae_of_all _ (gaussianShiftCost_nonneg hM)
  have h := klDiv_gaussianSmooth_shift hM τ ν
  rw [← ofReal_integral_eq_lintegral_ofReal hcost hnonneg] at h
  have hfinite : klDiv τ.fst ν + ENNReal.ofReal (∫ xy, gaussianShiftCost M xy ∂τ) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hν, ENNReal.ofReal_ne_top⟩
  refine ⟨ne_top_of_le_ne_top hfinite h, ?_⟩
  have hreal := ENNReal.toReal_mono hfinite h
  rwa [ENNReal.toReal_add hν ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)] at hreal

/-- A lower bound on the noise covariance gives a Euclidean displacement bound. -/
theorem klDiv_gaussianSmooth_shift_norm_sq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {r : ℝ} (hr : 0 < r) (hMr : r • 1 ≤ M)
    (τ : Measure (Space n × Space n)) (ν : Measure (Space n)) [IsFiniteMeasure τ]
    [IsFiniteMeasure ν] :
    klDiv (gaussianSmooth M τ.snd) (gaussianSmooth M ν) ≤ klDiv τ.fst ν +
      ∫⁻ xy, ENNReal.ofReal (‖xy.2 - xy.1‖ ^ 2 / (2 * r)) ∂τ :=
  (klDiv_gaussianSmooth_shift hM τ ν).trans
    (add_le_add_right (lintegral_mono fun xy => ENNReal.ofReal_le_ofReal
      (gaussianShiftCost_le hr hMr xy)) _)

theorem klDiv_gaussianSmooth_isotropic_shift {r : ℝ} (hr : 0 < r)
    (τ : Measure (Space n × Space n)) (ν : Measure (Space n)) [IsFiniteMeasure τ]
    [IsFiniteMeasure ν] :
    klDiv (gaussianSmooth (r • 1) τ.snd) (gaussianSmooth (r • 1) ν) ≤ klDiv τ.fst ν +
      ∫⁻ xy, ENNReal.ofReal (‖xy.2 - xy.1‖ ^ 2 / (2 * r)) ∂τ :=
  klDiv_gaussianSmooth_shift_norm_sq (PosDef.one.smul hr) hr le_rfl τ ν

/-- The Euclidean displacement bound with finite input divergence and second moment. -/
theorem klDiv_gaussianSmooth_shift_norm_sq_real {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {r : ℝ} (hr : 0 < r) (hMr : r • 1 ≤ M) (τ : Measure (Space n × Space n))
    (ν : Measure (Space n)) [IsFiniteMeasure τ] [IsFiniteMeasure ν] (hν : klDiv τ.fst ν ≠ ∞)
    (hcost : Integrable (fun xy : Space n × Space n => ‖xy.2 - xy.1‖ ^ 2) τ) :
    klDiv (gaussianSmooth M τ.snd) (gaussianSmooth M ν) ≠ ∞ ∧
      (klDiv (gaussianSmooth M τ.snd) (gaussianSmooth M ν)).toReal ≤
        (klDiv τ.fst ν).toReal + (∫ xy, ‖xy.2 - xy.1‖ ^ 2 ∂τ) / (2 * r) := by
  have hnonneg : 0 ≤ᵐ[τ] (fun xy : Space n × Space n => ‖xy.2 - xy.1‖ ^ 2 / (2 * r)) :=
    ae_of_all _ fun _ => by positivity
  have h := klDiv_gaussianSmooth_shift_norm_sq hM hr hMr τ ν
  rw [← ofReal_integral_eq_lintegral_ofReal (hcost.div_const _) hnonneg, integral_div] at h
  have hfinite : klDiv τ.fst ν +
      ENNReal.ofReal ((∫ xy, ‖xy.2 - xy.1‖ ^ 2 ∂τ) / (2 * r)) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hν, ENNReal.ofReal_ne_top⟩
  refine ⟨ne_top_of_le_ne_top hfinite h, ?_⟩
  have hreal := ENNReal.toReal_mono hfinite h
  have hpos : 0 ≤ (∫ xy, ‖xy.2 - xy.1‖ ^ 2 ∂τ) / (2 * r) :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  rwa [ENNReal.toReal_add hν ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpos] at hreal

theorem klDiv_gaussianSmooth_isotropic_shift_real {r : ℝ} (hr : 0 < r)
    (τ : Measure (Space n × Space n)) (ν : Measure (Space n)) [IsFiniteMeasure τ]
    [IsFiniteMeasure ν] (hν : klDiv τ.fst ν ≠ ∞)
    (hcost : Integrable (fun xy : Space n × Space n => ‖xy.2 - xy.1‖ ^ 2) τ) :
    klDiv (gaussianSmooth (r • 1) τ.snd) (gaussianSmooth (r • 1) ν) ≠ ∞ ∧
      (klDiv (gaussianSmooth (r • 1) τ.snd) (gaussianSmooth (r • 1) ν)).toReal ≤
        (klDiv τ.fst ν).toReal + (∫ xy, ‖xy.2 - xy.1‖ ^ 2 ∂τ) / (2 * r) :=
  klDiv_gaussianSmooth_shift_norm_sq_real (PosDef.one.smul hr) hr le_rfl τ ν hν hcost

/-- Apply the shift inequality to each conditional coupling and retain the
conditioning observation in the joint law. -/
theorem klDiv_gaussianSmooth_shift_conditional {α : Type*} [MeasurableSpace α]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (τ : Kernel α (Space n × Space n))
    (η : Kernel α (Space n)) [IsMarkovKernel τ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ (gaussianNoiseKernel M ∘ₖ τ.snd)) (ν ⊗ₘ (gaussianNoiseKernel M ∘ₖ η)) ≤
      klDiv μ ν + ∫⁻ a, (klDiv (τ a).fst (η a) +
        ∫⁻ xy, ENNReal.ofReal (gaussianShiftCost M xy) ∂(τ a)) ∂μ := by
  refine klDiv_compProd_le_add_lintegral_bound μ ν _ _ _ (ae_of_all _ ?_)
  intro a
  rw [Kernel.comp_apply, Kernel.comp_apply, Kernel.snd_apply]
  exact klDiv_gaussianSmooth_shift hM (τ a) (η a)

end Networks.Heat
