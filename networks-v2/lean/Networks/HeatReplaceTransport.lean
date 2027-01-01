import Networks.HeatTransportKnothe
import Networks.HeatShiftChain
import Mathlib.Probability.Kernel.CondDistrib

/-! Conditional Gaussian transportation on an extension of the original
probability space. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix
open scoped ENNReal Matrix.Norms.L2Operator

private theorem map_compProd_comap {U D E : Type*}
    [MeasurableSpace U] [MeasurableSpace D] [MeasurableSpace E]
    (μ : Measure U) [IsFiniteMeasure μ] {a : U → D} (ha : Measurable a)
    (κ : Kernel D E) [IsMarkovKernel κ] :
    (μ ⊗ₘ κ.comap a ha).map (fun p => (a p.1, p.2)) = (μ.map a) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) ha]
  exact lintegral_congr fun _ => rfl

variable {U : Type*} {A : Type} [MeasurableSpace U] [MeasurableSpace A]
variable {n : ℕ}

local notation "E" => Space n

/-- Add a transported Gaussian to an ambient experiment, conditionally on a
label. The resulting label and Gaussian have their product law. -/
theorem gaussian_transport_extend
    (μ : Measure U) [IsProbabilityMeasure μ]
    {a : U → A} {x : U → E} (ha : Measurable a) (hx : Measurable x)
    [MeasurableSpace.CountableOrCountablyGenerated A E]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    ∃ (post : Kernel (A × E) E) (_ : IsMarkovKernel post),
      let η := μ ⊗ₘ post.comap (fun w => (a w, x w)) (ha.prodMk hx)
      IsProbabilityMeasure η ∧ η.map Prod.fst = μ ∧
      η.map (fun p => (a p.1, p.2)) = (μ.map a).prod (multivariateGaussian 0 H) ∧
      (∫⁻ p, ENNReal.ofReal (‖x p.1 - p.2‖ ^ 2) ∂η) ≤
        ENNReal.ofReal (2 * ‖H‖) *
          klDiv (μ.map (fun w => (a w, x w))) ((μ.map a).prod (multivariateGaussian 0 H)) := by
  let G := multivariateGaussian (0 : E) H
  let θ := condDistrib x a μ
  have haμ : IsProbabilityMeasure (μ.map a) := inferInstance
  obtain ⟨κ, hκ, hκx, hκg, hκcost⟩ := Heat.gaussian_transport_kernel θ 0 hH
  let Q := (μ.map a) ⊗ₘ κ
  let f : A × (E × E) → (A × E) × E := fun p => ((p.1, p.2.1), p.2.2)
  let inv : (A × E) × E → A × (E × E) := fun p => (p.1.1, (p.1.2, p.2))
  have hf : Measurable f := by fun_prop
  have hinv : Measurable inv := by fun_prop
  let R := Q.map f
  have hR : IsProbabilityMeasure R := inferInstance
  have hθ : κ.map Prod.fst = θ := Kernel.ext fun a => by
    rw [Kernel.map_apply _ measurable_fst, hκx]
  have hG : κ.map Prod.snd = Kernel.const A G := Kernel.ext fun a => by
    rw [Kernel.map_apply _ measurable_snd, Kernel.const_apply, hκg]
  have hRa : R.map Prod.fst = μ.map (fun w => (a w, x w)) := by
    rw [Measure.map_map measurable_fst hf]
    change Q.map (Prod.map id Prod.fst) = _
    rw [← Measure.compProd_map measurable_fst, hθ, compProd_map_condDistrib ha.aemeasurable hx.aemeasurable]
  let post := condDistrib Prod.snd Prod.fst R
  let b : U → A × E := fun w => (a w, x w)
  have hb : Measurable b := ha.prodMk hx
  let η := μ ⊗ₘ post.comap b hb
  have hη : IsProbabilityMeasure η := inferInstance
  let t : U × E → (A × E) × E := fun p => (b p.1, p.2)
  have ht : Measurable t := by fun_prop
  have he : η.map t = R := by
    rw [map_compProd_comap μ hb post]
    rw [← hRa, compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable]
    rw [show (fun p : (A × E) × E => (p.1, p.2)) = id from rfl, Measure.map_id]
  have hmap : η.map (inv ∘ t) = Q := by
    rw [← Measure.map_map hinv ht, he, Measure.map_map hinv hf]
    rw [show inv ∘ f = id from rfl, Measure.map_id]
  refine ⟨post, inferInstance, hη, Measure.fst_compProd μ (post.comap b hb), ?_, ?_⟩
  · change η.map (fun p => (a p.1, p.2)) = (μ.map a).prod G
    rw [← Measure.compProd_const]
    calc
      _ = (η.map (inv ∘ t)).map (Prod.map id Prod.snd) := by
        rw [Measure.map_map (by fun_prop) (hinv.comp ht)]
        rfl
      _ = _ := by rw [hmap, ← Measure.compProd_map measurable_snd, hG]
  · change (∫⁻ p, ENNReal.ofReal (‖x p.1 - p.2‖ ^ 2) ∂η) ≤
      ENNReal.ofReal (2 * ‖H‖) *
        klDiv (μ.map b) ((μ.map a).prod G)
    have hm : Measurable (fun p : A × (E × E) => ENNReal.ofReal (‖p.2.1 - p.2.2‖ ^ 2)) :=
      by fun_prop
    calc
      _ = ∫⁻ p : A × (E × E), ENNReal.ofReal (‖p.2.1 - p.2.2‖ ^ 2) ∂Q := by
        rw [← hmap, lintegral_map hm (hinv.comp ht)]
        rfl
      _ ≤ ∫⁻ u, ENNReal.ofReal (2 * ‖H‖) * klDiv (θ u) G ∂μ.map a := by
        rw [Measure.lintegral_compProd hm]
        exact lintegral_mono hκcost
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [← Measure.compProd_const, ← compProd_map_condDistrib ha.aemeasurable hx.aemeasurable]
        rw [Heat.klDiv_compProd_eq_add_lintegral', klDiv_self, zero_add]
        rfl

end Networks.HeatReplace
