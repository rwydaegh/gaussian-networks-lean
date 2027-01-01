import Networks.HeatReplaceTaylorIntegral
import Networks.HeatDensityEntropy
import Networks.HeatFlowBounds
import Mathlib.MeasureTheory.Function.L2Space

/-! Entropy comparison from Gaussian replacement under a coupling. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory
open scoped BigOperators ENNReal MatrixOrder

namespace Networks.HeatReplace

open Heat HeatFlow

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {n : ℕ}

private theorem integrate_density_marginal {μ : Measure (Space n × Space n)}
    {Z : Space n × Space n → Space n} (hZ : Measurable Z) {f g : Space n → ℝ}
    (hmap : Measure.map Z μ = volume.withDensity (fun y => ENNReal.ofReal (f y)))
    (hf : Measurable f) (hf₀ : ∀ y, 0 ≤ f y) (hi : Integrable (fun y => f y * g y)) :
    Integrable (fun z => g (Z z)) μ ∧ (∫ z, g (Z z) ∂μ) = ∫ y, f y * g y := by
  have hmeas : Measurable (fun y => ENNReal.ofReal (f y)) := hf.ennreal_ofReal
  have hfin : ∀ᵐ y ∂volume, ENNReal.ofReal (f y) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hig : Integrable g (Measure.map Z μ) := by
    rw [hmap, integrable_withDensity_iff_integrable_smul' hmeas hfin]
    simpa only [ENNReal.toReal_ofReal (hf₀ _), smul_eq_mul] using hi
  refine ⟨hig.comp_measurable hZ, ?_⟩
  rw [← integral_map hZ.aemeasurable hig.aestronglyMeasurable, hmap,
    integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  simp only [ENNReal.toReal_ofReal (hf₀ _), smul_eq_mul]

private theorem integrable_scorePairing {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {μ : Measure (Space n × Space n)} (hleft : MemLp Prod.fst 2 μ)
    (hright : MemLp Prod.snd 2 μ) (hconst : MemLp (fun _ : Space n × Space n => (1 : ℝ)) 2 μ) :
    Integrable (scorePairing p X H) μ := by
  obtain ⟨C, hC, hc⟩ := exists_abs_score_le X hH hp hp1
  have hbound : MemLp (fun z : Space n × Space n => C * (1 + ‖z.2‖)) 2 μ :=
    (hconst.add hright.norm).const_mul C
  have hd : MemLp (fun z : Space n × Space n => z.1 - z.2) 2 μ := hleft.sub hright
  unfold scorePairing
  refine integrable_finsetSum _ fun i _ => ?_
  have hcoord : MemLp (fun z : Space n × Space n => (z.1 - z.2) i) 2 μ := by
    apply hd.norm.mono' (by fun_prop)
    exact ae_of_all _ fun z => PiLp.norm_apply_le (z.1 - z.2) i
  have hs : Continuous (fun y => score p X H y i) := by
    unfold score
    apply Continuous.div ?_ (contDiff_mixtureDensity p X H 0).continuous
      (fun y => (mixtureDensity_pos X hH hp hp1 y).ne')
    unfold pdfGrad componentScore
    simp only [Matrix.mulVec, dotProduct]
    have := (contDiff_gaussianDensity H 0).continuous
    fun_prop
  have hsi : MemLp (fun z : Space n × Space n => score p X H z.2 i) 2 μ := by
    apply hbound.mono' (hs.comp continuous_snd).aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hc z.2 i
  exact hcoord.integrable_mul hsi

/-- The entropy replacement bound under a coupling of the actual and reference
observations. The second marginal is the law at which the score is evaluated. -/
theorem h0_sub_le_scorePairing {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hHlo : (1 / 2 : ℝ) • (1 : CovMatrix n) ≤ H)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {q : Γ → ℝ} (Y : Γ → Space n) {R : CovMatrix n}
    (hR : R.PosDef) (hq : ∀ γ, 0 ≤ q γ) (hq1 : ∑ γ, q γ = 1)
    (μ : Measure (Space n × Space n))
    (hact : Measure.map Prod.fst μ = volume.withDensity (fun y => ENNReal.ofReal (mixtureDensity q Y R y)))
    (href : Measure.map Prod.snd μ = volume.withDensity (fun y => ENNReal.ofReal (mixtureDensity p X H y))) :
    h0 (mixtureDensity q Y R) - h0 (mixtureDensity p X H) ≤
      2 * (∫ z, scorePairing p X H z ∂μ) + 2 * (∫ z, ‖z.1 - z.2‖ ^ 2 ∂μ) := by
  let f := mixtureDensity q Y R
  let g := mixtureDensity p X H
  have hf : ∀ y, 0 < f y := mixtureDensity_pos Y hR hq hq1
  have hg : ∀ y, 0 < g y := mixtureDensity_pos X hH hp hp1
  have hfm : Measurable f := (contDiff_mixtureDensity q Y R 0).continuous.measurable
  have hgm : Measurable g := (contDiff_mixtureDensity p X H 0).continuous.measurable
  have hff : Integrable (fun y => f y * Real.log (f y)) :=
    integrable_mixtureDensity_log_mixtureDensity Y Y hR hR hq hq1 hq hq1
  have hfg : Integrable (fun y => f y * Real.log (g y)) :=
    integrable_mixtureDensity_log_mixtureDensity Y X hR hH hq hq1 hp hp1
  have hgg : Integrable (fun y => g y * Real.log (g y)) :=
    integrable_mixtureDensity_log_mixtureDensity X X hH hH hp hp1 hp hp1
  have hkl := integrable_densityKL hf hg hff hfg
  have hG := densityKL_nonneg hf hg
    (mixtureDensity_integrable q Y hR) (mixtureDensity_integrable p X hH)
    (mixtureDensity_integral Y hR hq hq1) (mixtureDensity_integral X hH hp hp1) hkl
  have he : densityKL f g = (∫ y, f y * Real.log (f y)) - (∫ y, f y * Real.log (g y)) := by
    calc
      densityKL f g = ∫ y, f y * Real.log (f y) - f y * Real.log (g y) := by
        unfold densityKL
        apply integral_congr_ae
        exact ae_of_all _ fun y => by simp only [Real.log_div (hf y).ne' (hg y).ne', mul_sub]
      _ = _ := integral_sub hff hfg
  change 0 ≤ densityKL f g at hG
  rw [he] at hG
  obtain ⟨hfi, hfe⟩ := integrate_density_marginal measurable_fst (g := fun y => -Real.log (g y))
    hact hfm (fun y => (hf y).le) (by simpa only [mul_neg, neg_one_mul] using hfg.const_mul (-1))
  obtain ⟨hgi, hge⟩ := integrate_density_marginal measurable_snd (g := fun y => -Real.log (g y))
    href hgm (fun y => (hg y).le) (by simpa only [mul_neg, neg_one_mul] using hgg.const_mul (-1))
  have hleft : MemLp Prod.fst 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (integrate_density_marginal measurable_fst hact hfm (fun y => (hf y).le)
        (mixtureDensity_integrable_norm_pow q Y hR 2)).1
  have hright : MemLp Prod.snd 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (integrate_density_marginal measurable_snd href hgm (fun y => (hg y).le)
        (mixtureDensity_integrable_norm_pow p X hH 2)).1
  have hconst : MemLp (fun _ : Space n × Space n => (1 : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (by
      simpa only [one_pow] using (integrate_density_marginal measurable_snd
        (g := fun _ => 1) href hgm (fun y => (hg y).le)
        (by simpa only [mul_one] using mixtureDensity_integrable p X hH)).1)
  have hscore := integrable_scorePairing X hH hp hp1 hleft hright hconst
  have hsq := (memLp_two_iff_integrable_sq_norm (f := fun z : Space n × Space n => z.1 - z.2)
    (by fun_prop)).mp (hleft.sub hright)
  have ht := crossEntropy_shift_le_norm_sq X hH hHlo hp hp1 μ hfi hgi hscore hsq
  rw [hfe, hge] at ht
  change h0 f - h0 g ≤ _
  simp only [h0, mul_neg, integral_neg] at ht ⊢
  linarith

end Networks.HeatReplace
