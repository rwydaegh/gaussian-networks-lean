import Networks.NoisyGaussianScore
import Networks.NoisyGaussianExperiment

/-! The decoder uses a convolution density, so its score normalizes even when
the observation has been fixed. Under the channel law this same convolution
agrees almost everywhere with the Gaussian output density. -/

noncomputable section

namespace Networks.NoisyScore

open MeasureTheory ProbabilityTheory Matrix NoisyGaussian
open Letters.Channel (Space)
open Capacity.NoiseComparison (densityMeasure differentialEntropy entropy_density gaussian_density)
open scoped ENNReal

variable {m n k l : ℕ} (C : CutExperiment m n k l)

def noiseDensity (q : Fin n → Bool) : Space n → ℝ :=
  (gaussian_bounded_density (noiseCov_posDef q)).choose

theorem noiseDensity_spec (q : Fin n → Bool) :
    Measurable (noiseDensity q) ∧ (∀ x, 0 < noiseDensity q x) ∧
    (∃ b, ∀ x, noiseDensity q x ≤ b) ∧
    multivariateGaussian 0 (noiseCov q) = densityMeasure (noiseDensity q) ∧
    Integrable (fun x => Real.log (noiseDensity q x)) (multivariateGaussian 0 (noiseCov q)) := by
  obtain ⟨b, hm, hp, hb, hl, hlog⟩ := (gaussian_bounded_density (noiseCov_posDef q)).choose_spec
  exact ⟨hm, hp, ⟨b, hb⟩, hl, gaussian_log_integrable hlog⟩

/-- Subtract the known-input shift before passing the observation `y`. -/
def signalScore (x : Space m) (y : Space n) : ℝ :=
  additiveScore (multivariateGaussian 0 1) C.crossing.toEuclideanLin
    (noiseDensity C.quantized) x y

theorem measurable_signalScore :
    Measurable (fun p : Space m × Space n => signalScore C p.1 p.2) :=
  measurable_additiveScore _ C.crossing.toEuclideanLin.continuous_of_finiteDimensional.measurable
    (noiseDensity_spec C.quantized).1

theorem lintegral_exp_signalScore (y : Space n) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (signalScore C x y)) ∂multivariateGaussian 0 1) = 1 := by
  obtain ⟨hm, hp, ⟨b, hb⟩, _⟩ := noiseDensity_spec C.quantized
  exact additiveScore_normalized _
    C.crossing.toEuclideanLin.continuous_of_finiteDimensional.measurable hm hp hb y

end Networks.NoisyScore
