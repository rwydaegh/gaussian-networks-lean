import Networks.HeatShiftCoupling
import Networks.HeatShiftGaussian
import Networks.HeatShiftKernel
import Networks.HeatTransportKnothe

/-! Gaussian transportation followed by independent smoothing at a reduced gain. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The kernel for a scalar gain and then a fresh isotropic Gaussian. -/
def faintGainKernel (v a : ℝ) : Kernel (Space n) (Space n) :=
  (gaussianNoiseKernel (v • 1)).comap (fun x : Space n => a • x) (by fun_prop)

instance (v a : ℝ) : IsMarkovKernel (faintGainKernel (n := n) v a) := by
  unfold faintGainKernel
  infer_instance

theorem faintGainKernel_comp_measure (v a : ℝ) (μ : Measure (Space n)) :
    faintGainKernel v a ∘ₘ μ =
      gaussianSmooth (v • 1) (μ.map (fun x => a • x)) := by
  have hf : Measurable (fun x : Space n => a • x) := by fun_prop
  unfold faintGainKernel
  change _ = gaussianNoiseKernel (v • 1) ∘ₘ μ.map (fun x => a • x)
  rw [← Measure.deterministic_comp_eq_map hf, Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap]

/-- A common scalar gain followed by isotropic Gaussian noise contracts
KL to a Gaussian reference by at most the scaled reference covariance
norm divided by the noise variance. -/
theorem klDiv_gaussianSmooth_scaled_le (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    (m : Space n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (a : ℝ) {v : ℝ} (hv : 0 < v) :
    klDiv (gaussianSmooth (v • 1) (μ.map (fun x => a • x)))
      (gaussianSmooth (v • 1) ((multivariateGaussian m H).map (fun x => a • x))) ≤
        ENNReal.ofReal (a ^ 2 * ‖H‖ / v) * klDiv μ (multivariateGaussian m H) := by
  obtain ⟨κ, hκ, hfst, hsnd, hcost⟩ :=
    gaussian_transport_kernel (Kernel.const Unit μ) m hH
  let _ : IsMarkovKernel κ := hκ
  let η := κ ()
  let τ := η.map Prod.swap
  let ν := multivariateGaussian m H
  let K := faintGainKernel (n := n) v a
  have hτf : τ.fst = ν := by
    change (η.map Prod.swap).map Prod.fst = _
    rw [Measure.map_map measurable_fst (by fun_prop)]
    exact hsnd ()
  have hτs : τ.snd = μ := by
    change (η.map Prod.swap).map Prod.snd = _
    rw [Measure.map_map measurable_snd (by fun_prop)]
    exact hfst ()
  have hproc := klDiv_kernel_coupling_le τ ν K K
  rw [hτf, hτs, klDiv_self, zero_add] at hproc
  change klDiv (_ ∘ₘ μ) (_ ∘ₘ ν) ≤ _ at hproc
  rw [faintGainKernel_comp_measure, faintGainKernel_comp_measure] at hproc
  refine hproc.trans ?_
  have hkernel (z : Space n × Space n) :
      klDiv (K z.2) (K z.1) =
        ENNReal.ofReal (a ^ 2 / (2 * v)) * ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) := by
    simp only [K, faintGainKernel, Kernel.comap_apply, gaussianNoiseKernel_apply,
      klDiv_multivariateGaussian_isotropic_shift hv, ← smul_sub, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hkernel]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · have hs : (∫⁻ z : Space n × Space n, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂τ) ≤
        ENNReal.ofReal (2 * ‖H‖) * klDiv μ ν := by
      unfold τ
      rw [lintegral_map (by fun_prop) (by fun_prop)]
      exact hcost ()
    calc
      _ ≤ ENNReal.ofReal (a ^ 2 / (2 * v)) *
          (ENNReal.ofReal (2 * ‖H‖) * klDiv μ ν) := by gcongr
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp

/-- Weak Gaussian smoothing contracts conditional divergence while retaining
the original conditioning variable. The Gaussian mean may vary with it. -/
theorem klDiv_compProd_scaled_gaussian_le {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountableOrCountablyGenerated α (Space n)]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel α (Space n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (m : α → Space n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hη : ∀ y, η y = multivariateGaussian (m y) H)
    (a : ℝ) {v : ℝ} (hv : 0 < v) :
    klDiv (μ ⊗ₘ (faintGainKernel v a ∘ₖ κ)) (ν ⊗ₘ (faintGainKernel v a ∘ₖ η)) ≤
      klDiv μ ν + ENNReal.ofReal (a ^ 2 * ‖H‖ / v) * klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  let K := faintGainKernel (n := n) v a
  have hpt : ∀ y, klDiv ((K ∘ₖ κ) y) ((K ∘ₖ η) y) ≤
      ENNReal.ofReal (a ^ 2 * ‖H‖ / v) * klDiv (κ y) (η y) := by
    intro y
    rw [Kernel.comp_apply, Kernel.comp_apply, hη y]
    dsimp only [K]
    rw [faintGainKernel_comp_measure, faintGainKernel_comp_measure]
    exact klDiv_gaussianSmooth_scaled_le (κ y) (m y) hH a hv
  calc
    _ ≤ klDiv μ ν + ∫⁻ y, ENNReal.ofReal (a ^ 2 * ‖H‖ / v) * klDiv (κ y) (η y) ∂μ :=
      klDiv_compProd_le_add_lintegral_bound μ ν _ _ _ (ae_of_all _ hpt)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      rw [klDiv_compProd_eq_add_lintegral']
      exact le_add_left le_rfl

end Networks.Heat
