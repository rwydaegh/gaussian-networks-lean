import Networks.HeatCrossFinite
import Networks.LupinDiscrete
import Mathlib.MeasureTheory.Integral.Prod

/-! The constant score pairing depends only on the signal atoms and the
two centered noise marginals conditional on the observed label. -/

noncomputable section

open scoped BigOperators InnerProductSpace Classical

namespace Networks.HeatReplace

open Heat Letters.Channel MeasureTheory ProbabilityTheory LupinDiscrete

variable {n : ℕ}

private theorem centered_noise_pair {Ω U : Type*} [MeasurableSpace Ω]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {μ : Measure Ω} {ν : Measure U} [IsFiniteMeasure ν] {γ : Measure (Space n)}
    [IsFiniteMeasure γ] {a : Ω → U} {Z : Ω → Space n} (ha : Measurable a)
    (hZ : Measurable Z) (hmap : μ.map (fun x => (a x, Z x)) = ν.prod γ)
    (hi : Integrable id γ) (hzero : (∫ z, z ∂γ) = 0) (v : U → Space n) :
    Integrable (fun x => ⟪Z x, v (a x)⟫_ℝ) μ ∧
      (∫ x, ⟪Z x, v (a x)⟫_ℝ ∂μ) = 0 := by
  let f (z : U × Space n) : ℝ := ⟪z.2, v z.1⟫_ℝ
  obtain ⟨K, hK⟩ := (Set.finite_range (fun u => ‖v u‖)).bddAbove
  have hb (u : U) : ‖v u‖ ≤ K := hK (Set.mem_range_self u)
  have hv : Measurable v := measurable_of_finite _
  have hf : Measurable f := measurable_snd.inner (hv.comp measurable_fst)
  have hfi : Integrable f (ν.prod γ) := by
    refine ((hi.norm.comp_snd ν).mul_const K).mono' hf.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hb z.1) (norm_nonneg _))
  have hm : Measurable (fun x => (a x, Z x)) := ha.prodMk hZ
  have hfm : Integrable f (μ.map (fun x => (a x, Z x))) := hmap.symm ▸ hfi
  refine ⟨hfm.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable hfm.aestronglyMeasurable, hmap, integral_prod f hfi]
  have h (u : U) : (∫ z, f (u,z) ∂γ) = 0 := by
    change (∫ z, ⟪z, v u⟫_ℝ ∂γ) = 0
    calc
      _ = ∫ z, ⟪v u, z⟫_ℝ ∂γ :=
        integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)
      _ = _ := by
        rw [integral_inner (show Integrable (fun z : Space n => z) γ from hi),
          hzero, inner_zero_right]
  change (∫ u, ∫ z, f (u,z) ∂γ ∂ν) = 0
  simp only [h, integral_zero]

/-- Pair the displacement with a vector determined by one finite label.
The two noise variables need only have centered laws independent of that label.
Their joint law may depend on the signal. -/
theorem integral_constant_pair_of_maps {Γ Ω U : Type*} [MeasurableSpace Γ]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {μ : Measure Γ} {ω : Γ → Ω} (hω : Measurable ω)
    {p : Ω → ℝ} (hp : p ∈ Posterior.simplex Ω) (hmap : μ.map ω = law p)
    (g : Ω → U) (L : Ω → Space n) (r : ℝ) (v : U → Space n)
    {Z G : Γ → Space n} (hZ : Measurable Z) (hG : Measurable G)
    {νZ νG : Measure (Space n)} [IsFiniteMeasure νZ] [IsFiniteMeasure νG]
    (hmapZ : μ.map (fun x => (g (ω x), Z x)) = ((law p).map g).prod νZ)
    (hmapG : μ.map (fun x => (g (ω x), G x)) = ((law p).map g).prod νG)
    (hZi : Integrable id νZ) (hGi : Integrable id νG)
    (hZ₀ : (∫ z, z ∂νZ) = 0) (hG₀ : (∫ z, z ∂νG) = 0) :
    (∫ x, ⟪r • L (ω x) + Z x - G x, v (g (ω x))⟫_ℝ ∂μ) =
      r * crossAverage p L (v ∘ g) := by
  let : IsProbabilityMeasure (law p) := law_probability hp
  have hg : Measurable (g ∘ ω) := (measurable_of_finite g).comp hω
  obtain ⟨hZint, hZzero⟩ := centered_noise_pair hg hZ hmapZ hZi hZ₀ v
  obtain ⟨hGint, hGzero⟩ := centered_noise_pair hg hG hmapG hGi hG₀ v
  simp only [Function.comp_apply] at hZint hGint hZzero hGzero
  let f (x : Ω) : ℝ := ⟪L x, v (g x)⟫_ℝ
  have hf : Integrable f (law p) := by
    rw [← Measure.sum_smul_dirac (law p)]
    exact integrable_sum_dirac (fun _ => measure_ne_top _ _) (hasSum_fintype _).summable
  have hfm : Integrable f (μ.map ω) := hmap.symm ▸ hf
  have hfi : Integrable (fun x => f (ω x)) μ := hfm.comp_measurable hω
  have hsum : (∫ x, f x ∂law p) = crossAverage p L (v ∘ g) := by
    rw [integral_fintype hf, crossAverage]
    exact Finset.sum_congr rfl fun x _ => by
      change mass (law p) x * f x = p x * f x
      rw [mass_law hp.1]
  simp_rw [inner_sub_left, inner_add_left, real_inner_smul_left]
  change (∫ x, r * f (ω x) + ⟪Z x, v (g (ω x))⟫_ℝ - ⟪G x, v (g (ω x))⟫_ℝ ∂μ) = _
  have hsub := integral_sub ((hfi.const_mul r).add hZint) hGint
  have hadd := integral_add (hfi.const_mul r) hZint
  change (∫ x, r * f (ω x) + ⟪Z x, v (g (ω x))⟫_ℝ - ⟪G x, v (g (ω x))⟫_ℝ ∂μ) =
    (∫ x, r * f (ω x) + ⟪Z x, v (g (ω x))⟫_ℝ ∂μ) -
      (∫ x, ⟪G x, v (g (ω x))⟫_ℝ ∂μ) at hsub
  change (∫ x, r * f (ω x) + ⟪Z x, v (g (ω x))⟫_ℝ ∂μ) =
    (∫ x, r * f (ω x) ∂μ) + (∫ x, ⟪Z x, v (g (ω x))⟫_ℝ ∂μ) at hadd
  rw [hsub, hadd, integral_const_mul, hZzero, hGzero, add_zero, sub_zero,
    ← integral_map hω.aemeasurable hfm.aestronglyMeasurable, hmap, hsum]

end Networks.HeatReplace
