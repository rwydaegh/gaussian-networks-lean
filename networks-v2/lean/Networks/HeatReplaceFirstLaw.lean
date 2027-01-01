import Networks.HeatReplaceFirstKernel
import Networks.HeatReplaceResampleKernel

/-! The first Gaussian coupling retains the original noise and uses the other
words only through the smoothed interference. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix
open Networks.Heat
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

variable {Ω J : Type*} [Fintype Ω] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass Ω]
variable {n : ℕ}

local notation "E" => Space n

/-- One marginal transport kernel gives all the conditional laws of the first
coupling. Its first coordinate is the original independent noise. -/
theorem first_coupling_law {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (rest : Ω → J) (L : J → E) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    ∃ (ν : J → Measure (E × E)) (_ : ∀ j, IsProbabilityMeasure (ν j)),
      let η := Resample.wordNoiseLaw p rest ν
      let d : Ω × (E × E) → ℝ :=
        fun z => ‖Real.sqrt (a * s) • L (rest z.1) + z.2.1 - z.2.2‖ ^ 2
      (∀ j, (ν j).map Prod.fst = multivariateGaussian 0 (a • 1)) ∧
      η.map (fun z => z.2.2) = multivariateGaussian 0 (a • H) ∧
      Integrable d η ∧
      (∫ z, d z ∂η) ≤
        a * (2 * ‖H‖ * densityKL (mixtureDensity p (fun ω => Real.sqrt s • L (rest ω)) 1)
          (gaussianDensity H)) := by
  let m : J → E := fun j => Real.sqrt s • L j
  let μj : J → Measure E := fun j => multivariateGaussian (m j) 1
  let μ := densityMeasure (mixtureDensity p (m ∘ rest) 1)
  let : IsProbabilityMeasure μ := mixtureDensity_isProbabilityMeasure _ PosDef.one hp hp1
  obtain ⟨hKL, hEq⟩ := mixture_density_klDiv (m ∘ rest) PosDef.one 0 hH hp hp1
  obtain ⟨κ, hκ, hG, hint, hcost⟩ := gaussian_transport_marginal_extend μ hH hKL
  let g : J → E × E → E × E :=
    fun j z => (Real.sqrt a • (z.1 - m j), Real.sqrt a • z.2)
  have hg (j : J) : Measurable (g j) := by dsimp [g]; fun_prop
  let ν : J → Measure (E × E) := fun j => (μj j ⊗ₘ κ).map (g j)
  let η := Resample.wordNoiseLaw p rest ν
  let U : Ω × (E × E) → E × E :=
    fun z => (Real.sqrt (a * s) • L (rest z.1) + z.2.1, z.2.2)
  let W : E × E → E × E := fun z => (Real.sqrt a • z.1, Real.sqrt a • z.2)
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hpair (ω : Ω) : Measurable (fun z : E × E => (ω,z)) := measurable_prodMk_left
  have hUg (ω : Ω) :
      (U ∘ Prod.mk ω) ∘ g (rest ω) = W := by
    funext z
    dsimp [U, g, W, m]
    rw [Real.sqrt_mul ha.le, ← smul_smul, smul_sub]
    congr 1
    abel
  have hU : Measurable U := by
    have hm : Measurable (L ∘ rest) := measurable_of_finite _
    exact ((hm.comp measurable_fst).const_smul (Real.sqrt (a * s)) |>.add (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hμ : μ = ∑ ω, ENNReal.ofReal (p ω) • μj (rest ω) :=
    mixtureDensity_measure (m ∘ rest) PosDef.one hp
  have hsum : μ ⊗ₘ κ = ∑ ω, ENNReal.ofReal (p ω) • (μj (rest ω) ⊗ₘ κ) := by
    rw [hμ, ← Measure.sum_fintype, Measure.compProd_sum_left, Measure.sum_fintype]
    exact Finset.sum_congr rfl fun ω _ => Measure.compProd_smul_left _
  have hpairlaw : η.map U = (μ ⊗ₘ κ).map W := by
    unfold η Resample.wordNoiseLaw Resample.finiteKernelLaw LupinMixture.mix
    rw [Measure.map_finset_sum hU.aemeasurable, hsum, Measure.map_finset_sum hW.aemeasurable]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Measure.map_smul _ hU.aemeasurable, Measure.map_smul _ hW.aemeasurable]
    congr 1
    rw [Measure.map_map hU (hpair ω)]
    change (((μj (rest ω) ⊗ₘ κ).map (g (rest ω))).map (U ∘ Prod.mk ω)) = _
    rw [Measure.map_map (hU.comp (hpair ω)) (hg (rest ω)), hUg]
  have hν (j : J) : IsProbabilityMeasure (ν j) :=
    (Measure.isProbabilityMeasure_map_iff (hg j).aemeasurable).mpr inferInstance
  have hscale : Measurable (fun x : E => Real.sqrt a • x) := by fun_prop
  refine ⟨ν, hν, ?_, ?_, ?_⟩
  · intro j
    let shift : E → E := fun x => Real.sqrt a • (x - m j)
    have hshift : Measurable shift := by dsimp [shift]; fun_prop
    change ((μj j ⊗ₘ κ).map (g j)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hg j)]
    change (μj j ⊗ₘ κ).map (shift ∘ Prod.fst) = _
    rw [← Measure.map_map hshift measurable_fst]
    change (μj j ⊗ₘ κ).fst.map shift = _
    rw [Measure.fst_compProd]
    change (multivariateGaussian (m j) 1).map shift = _
    rw [← map_add_multivariateGaussian_zero 1 (m j), Measure.map_map hshift (by fun_prop)]
    simp only [Function.comp_def, shift, add_sub_cancel_left, multivariateGaussian_zero_one,
      Capacity.NoiseComparison.scale_gaussian ha]
  · change η.map (Prod.snd ∘ U) = _
    rw [← Measure.map_map measurable_snd hU, hpairlaw, Measure.map_map measurable_snd hW]
    change (μ ⊗ₘ κ).map ((fun x => Real.sqrt a • x) ∘ Prod.snd) = _
    rw [← Measure.map_map hscale measurable_snd, hG, map_smul_centered_gaussian hH.posSemidef,
      Real.sq_sqrt ha.le]
  · let c : E × E → ℝ := fun z => ‖z.1 - z.2‖ ^ 2
    have hc : Measurable c := by dsimp [c]; fun_prop
    have hscaled : c ∘ W = fun z => a * c z := by
      funext z
      simp only [Function.comp_apply, c, W, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt ha.le]
    have hi : Integrable c ((μ ⊗ₘ κ).map W) :=
      (integrable_map_measure hc.aestronglyMeasurable hW.aemeasurable).mpr (hscaled ▸ hint.const_mul a)
    have hd : Integrable (c ∘ U) η := (integrable_map_measure hc.aestronglyMeasurable
      hU.aemeasurable).mp (hpairlaw ▸ hi)
    refine ⟨hd, ?_⟩
    change (∫ z, c (U z) ∂η) ≤ _
    rw [← integral_map hU.aemeasurable hc.aestronglyMeasurable, hpairlaw,
      integral_map hW.aemeasurable hc.aestronglyMeasurable]
    change (∫ z, (c ∘ W) z ∂(μ ⊗ₘ κ)) ≤ _
    rw [hscaled, integral_const_mul]
    change (klDiv μ (multivariateGaussian 0 H)).toReal = _ at hEq
    rw [hEq] at hcost
    simp only [sub_zero] at hcost
    exact mul_le_mul_of_nonneg_left hcost ha.le

end Networks.HeatReplace
