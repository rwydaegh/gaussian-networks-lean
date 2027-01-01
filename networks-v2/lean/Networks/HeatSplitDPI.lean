import Networks.HeatSplitMean
import Networks.HeatSplitKL

/-! Independent noise shares. The cost of dependence is paid exactly
once when comparing the joint observation to a product of references. -/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal

variable {ι Ω : Type} [Fintype ι] [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] {n : ℕ} {p : Ω → ℝ} {D : ℝ}

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem kl_reference (hp : p ∈ Posterior.simplex Ω)
    (X : Ω → Space n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    klDiv (densityMeasure (mixtureDensity p X 1)) (multivariateGaussian 0 H) =
      ENNReal.ofReal (densityKL (mixtureDensity p X 1) (gaussianDensity H)) := by
  have he : densityMeasure (gaussianDensity H) = multivariateGaussian 0 H := by
    simpa only [densityMeasure,sub_zero] using gaussianDensity_measure 0 hH
  rw [← he,mixture_klDiv hp X hH]

/-- Add independently whitened shares and divide by the square root
of their count. All the signals may depend on the same latent atom. -/
theorem sum_dpi (hι : 0 < Fintype.card ι) (hp : p ∈ Posterior.simplex Ω)
    (X : Ω → ι → Space n) (C : ι → Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ i, (C i).PosDef)
    (hR : ((Real.sqrt (Fintype.card ι))⁻¹ ^ 2 • ∑ i, C i).PosDef)
    (hD : 0 ≤ D) (htc : ScalarIC.totalCorrelation ((LupinDiscrete.law p).map X) ≤
      ENNReal.ofReal D) :
    densityKL (mixtureDensity p
        (fun ω => (Real.sqrt (Fintype.card ι))⁻¹ • ∑ i, X ω i) 1)
      (gaussianDensity ((Real.sqrt (Fintype.card ι))⁻¹ ^ 2 • ∑ i, C i)) ≤
      D + ∑ i, densityKL (mixtureDensity p (fun ω => X ω i) 1) (gaussianDensity (C i)) := by
  let μ := (LupinDiscrete.law p).map X
  let ν := fun i => multivariateGaussian (0 : Space n) (C i)
  let a := (Real.sqrt (Fintype.card ι))⁻¹
  let f := fun y : ι → Space n => a • ∑ i, y i
  have hf : Measurable f := by unfold f; fun_prop
  let : IsProbabilityMeasure (LupinDiscrete.law p) := LupinDiscrete.law_probability hp
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite X).aemeasurable).mpr inferInstance
  have hm (i : ι) :
      klDiv ((noised μ).map (Function.eval i)) (ν i) =
        ENNReal.ofReal (densityKL (mixtureDensity p (fun ω => X ω i) 1)
          (gaussianDensity (C i))) := by
    unfold μ
    rw [noised_marginal hp X i]
    exact kl_reference hp _ (hC i)
  have hn (i : ι) : 0 ≤ densityKL (mixtureDensity p (fun ω => X ω i) 1)
      (gaussianDensity (C i)) := mixture_densityKL_nonneg hp _ (hC i)
  have he : (Measure.pi ν).map f = multivariateGaussian (0 : Space n) (a ^ 2 • ∑ i, C i) :=
    sum_law C (fun i => (hC i).posSemidef) a
  have h := klDiv_map_le (noised μ) (Measure.pi ν) hf
  rw [he, klDiv_pi_eq_totalCorrelation_add_sum] at h
  have hd := (totalCorrelation_noised_le μ).trans htc
  have hu := h.trans (add_le_add_left hd _)
  have hl : (noised μ).map f = densityMeasure (mixtureDensity p
      (fun ω => (Real.sqrt (Fintype.card ι))⁻¹ • ∑ i, X ω i) 1) := noised_mean hι hp X
  rw [hl,kl_reference hp _ hR] at hu
  simp_rw [hm] at hu
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hD
    (Finset.sum_nonneg fun i _ => hn i))).mp
  rw [ENNReal.ofReal_add hD (Finset.sum_nonneg fun i _ => hn i),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
  exact hu

end Networks.Heat.Split
