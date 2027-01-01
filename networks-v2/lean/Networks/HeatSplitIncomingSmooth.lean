import Networks.HeatSplitIncomingLaw
import Networks.HeatFaintSmooth

/-! Gaussian smoothing for the ordinary real-valued divergence of finite mixtures. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Matrix
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal Matrix.Norms.L2Operator

variable {n : ℕ}

theorem mixture_scaled_smooth_le {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (X : Ω → Space n) {N H : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (a : ℝ) {v : ℝ} (hv : 0 < v) :
    densityKL (mixtureDensity p (fun ω => a • X ω) (a ^ 2 • N + v • 1))
      (gaussianDensity (a ^ 2 • H + v • 1)) ≤
      a ^ 2 * ‖H‖ / v * densityKL (mixtureDensity p X N) (gaussianDensity H) := by
  let μ := densityMeasure (mixtureDensity p X N)
  have hμ : IsProbabilityMeasure μ := mixtureDensity_isProbabilityMeasure X hN hp hp1
  have hv' : (v • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := PosDef.one.smul hv
  have hn : (a ^ 2 • N + v • 1).PosDef := by
    rw [add_comm]
    exact hv'.add_posSemidef (hN.posSemidef.smul (sq_nonneg a))
  have hh : (a ^ 2 • H + v • 1).PosDef := by
    rw [add_comm]
    exact hv'.add_posSemidef (hH.posSemidef.smul (sq_nonneg a))
  have hk := klDiv_gaussianSmooth_scaled_le μ 0 hH a hv
  unfold μ at hk
  rw [gaussianSmooth_scaled_mixture X hN hp a hv',
    gaussianSmooth_scaled_gaussian 0 hH.posSemidef a hv'.posSemidef, smul_zero] at hk
  obtain ⟨hfin,hin⟩ := mixture_density_klDiv X hN 0 hH hp hp1
  obtain ⟨_,hout⟩ := mixture_density_klDiv (fun ω => a • X ω) hn 0 hh hp hp1
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hk
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hin, hout] at hr
  simpa only [sub_zero] using hr

end Networks.Heat
