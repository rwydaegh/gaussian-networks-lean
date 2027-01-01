import Networks.HeatReplaceResampleKernel
import Networks.HeatReplaceTransport

/-! Conditional transport from the copy experiment with its original noise marginal. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix
open Networks.Posterior
open scoped ENNReal Classical Matrix.Norms.L2Operator

namespace Networks.Heat.Resample

variable {Ω J U : Type*} {A : Type} [Fintype Ω] [Fintype A] [Fintype J]
  [MeasurableSpace J] [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace U]

/-- Attaching the conditional copies leaves the marginal of the ambient pair unchanged. -/
theorem copyNoiseLaw_map_ambient (m : ℕ) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (observe : Ω → A) {rest : Ω → J} (hr : Measurable rest) (ν : J → Measure U) :
    (copyNoiseLaw m p observe rest ν).map Prod.snd = (wordNoiseLaw p rest ν).map Prod.snd := by
  have hc := copyNoiseLaw_map_restNoise m p hp observe rest ν
  have hw := wordNoiseLaw_map_restNoise p hp rest hr ν
  have he := congrArg (fun R : Measure (J × U) => R.map Prod.snd) (hc.trans hw.symm)
  have hc' : Measurable (fun y : (J × (Fin m → A)) × U => (y.1.1, y.2)) := by fun_prop
  have hw' : Measurable (fun y : Ω × U => (rest y.1, y.2)) := by fun_prop
  rw [Measure.map_map measurable_snd hc', Measure.map_map measurable_snd hw'] at he
  exact he


omit [MeasurableSpace Ω] in
/-- Add a Gaussian independent of the copies while preserving the original
experiment. The KL bound is the information available to the copies about
the old noise. -/
theorem copyNoiseLaw_gaussian_transport {n m : ℕ} {p : Ω → ℝ} (hp : p ∈ simplex Ω)
    (observe : Ω → A) (rest : Ω → J) (ν : J → Measure U)
    [∀ j, IsProbabilityMeasure (ν j)] {g : U → Space n} (hg : Measurable g)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) {B : ℝ} (hB : 0 ≤ B)
    (hinfo : let M := copyNoiseLaw m p observe rest ν
      klDiv (M.map (fun y => (y.1.2, g y.2)))
        ((M.map (fun y => y.1.2)).prod (multivariateGaussian 0 H)) ≤ ENNReal.ofReal B) :
    let M := copyNoiseLaw m p observe rest ν
    ∃ η : Measure (((J × (Fin m → A)) × U) × Space n),
      IsProbabilityMeasure η ∧ η.map Prod.fst = M ∧
      η.map (fun y => (y.1.1.2, y.2)) =
        (M.map fun y => y.1.2).prod (multivariateGaussian 0 H) ∧
      Integrable (fun y => ‖g y.1.2 - y.2‖ ^ 2) η ∧
      (∫ y, ‖g y.1.2 - y.2‖ ^ 2 ∂η) ≤ 2 * ‖H‖ * B := by
  let W := (J × (Fin m → A)) × U
  let M : Measure W := copyNoiseLaw m p observe rest ν
  let a : W → (Fin m → A) := fun y => y.1.2
  let z : W → Space n := fun y => g y.2
  have ha : Measurable a := measurable_snd.comp measurable_fst
  have hz : Measurable z := hg.comp measurable_snd
  have hM : IsProbabilityMeasure M := probability_copyNoiseLaw m p observe rest ν hp
  obtain ⟨post, hpost, hη, hfst, hprod, hcost⟩ :=
    HeatReplace.gaussian_transport_extend M ha hz hH
  let η := M ⊗ₘ post.comap (fun y => (a y, z y)) (ha.prodMk hz)
  let d : W × Space n → ℝ := fun y => ‖z y.1 - y.2‖ ^ 2
  have hnonneg : 0 ≤ᵐ[η] d := ae_of_all _ fun _ => sq_nonneg _
  have hd : Measurable d := ((hz.comp measurable_fst).sub measurable_snd).norm.pow_const 2
  have hfinite : (∫⁻ y, ENNReal.ofReal (d y) ∂η) ≤ ENNReal.ofReal (2 * ‖H‖ * B) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖H‖)]
    refine hcost.trans ?_
    gcongr
  have hint : Integrable d η :=
    ⟨hd.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).mpr (hfinite.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * ‖H‖ * B)] at hfinite
  exact ⟨η, hη, hfst, hprod, hint, hfinite⟩

end Networks.Heat.Resample
