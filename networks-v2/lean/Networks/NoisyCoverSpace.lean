import Networks.NoisyCoverProduct
import Letters.Channel
import Mathlib.Probability.Distributions.Gaussian.Multivariate

namespace Networks.NoisyCover

open Set MeasureTheory ProbabilityTheory
open Letters.Channel (Space)
open scoped ENNReal NNReal

private theorem map_equiv_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) {d : β → ℝ≥0∞} (hd : Measurable d) :
    (μ.withDensity (d ∘ e)).map e = (μ.map e).withDensity d := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage e.measurable),
    ← lintegral_indicator hs, lintegral_map (hd.indicator hs) e.measurable]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ s <;> simp [hx]

/-- The product Gaussian law expressed in the block space used by the network code. -/
noncomputable def gaussianCompressionLaw {n : ℕ} (m : Space n) (v : ℝ≥0) : Measure (Space n) :=
  (Measure.pi fun j => gaussianReal (m j) v).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))

instance {n : ℕ} (m : Space n) (v : ℝ≥0) : IsProbabilityMeasure (gaussianCompressionLaw m v) := by
  unfold gaussianCompressionLaw
  infer_instance

/-- Likelihood after storing a relay's compression proposals with the known input mean
removed. In the network, `y` is the residual observation `Yᵢ − gᵢᵢ Xᵢ`. -/
noncomputable def gaussianCompressionDensity {n : ℕ} (v : ℝ≥0) (y z : Space n) : ℝ≥0∞ :=
  gaussianCompressionBlockDensity v 0 (WithLp.ofLp y) (WithLp.ofLp z)

theorem measurable_gaussianCompressionDensity {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (v : ℝ≥0) {y z : Ω → Space n} (hy : Measurable y) (hz : Measurable z) :
    Measurable fun ω => gaussianCompressionDensity v (y ω) (z ω) :=
  measurable_gaussianCompressionBlockDensity v measurable_const
    ((WithLp.measurable_ofLp 2 _).comp hy) ((WithLp.measurable_ofLp 2 _).comp hz)

theorem gaussianCompressionLaw_withDensity {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (y : Space n) :
    (gaussianCompressionLaw 0 v).withDensity (gaussianCompressionDensity v y) =
      gaussianCompressionLaw y 1 := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 v
  change (μ.map e).withDensity (gaussianCompressionDensity v y) = _
  have hd : Measurable (gaussianCompressionDensity v y) :=
    measurable_gaussianCompressionDensity v measurable_const measurable_id
  rw [← map_equiv_withDensity μ e hd]
  change ((Measure.pi fun j => gaussianReal ((0 : Fin n → ℝ) j) v).withDensity
    (gaussianCompressionBlockDensity v 0 (WithLp.ofLp y))).map e = _
  rw [gaussianReal_pi_withDensity_compressionLikelihood hv (0 : Fin n → ℝ) (WithLp.ofLp y)]
  rfl

theorem gaussianCompressionLaw_zero_one (n : ℕ) :
    gaussianCompressionLaw (0 : Space n) 1 = stdGaussian (Space n) := by
  exact map_pi_eq_stdGaussian

/-- Adding the proposed unit Gaussian quantization noise gives the exact normalized
one-block target law for the covering argument. -/
theorem gaussianCompressionLaw_test_channel {n : ℕ} (y : Space n) :
    (stdGaussian (Space n)).map (fun q => y + q) = gaussianCompressionLaw y 1 := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hy : Measurable (fun q : Space n => y + q) := measurable_const.add measurable_id
  rw [← gaussianCompressionLaw_zero_one, gaussianCompressionLaw, Measure.map_map hy e.measurable]
  change (Measure.pi fun _ : Fin n => gaussianReal 0 1).map
    (e ∘ fun q i => WithLp.ofLp y i + q i) = _
  have hz : Measurable (fun (q : Fin n → ℝ) i => WithLp.ofLp y i + q i) :=
    Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)
  rw [← Measure.map_map e.measurable hz, gaussianReal_pi_map_add]
  rfl

end Networks.NoisyCover
