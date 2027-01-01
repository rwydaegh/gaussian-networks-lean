import Networks.FullRelayModel
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-! One scalar use of the ideal channel, ordered as in the actual ensemble.
The first pair holds relay and destination noise. The next pair holds
source and relay inputs. The last vector is independent quantization noise. -/

noncomputable section

namespace Networks.NoisyTrajectory

open MeasureTheory ProbabilityTheory

abbrev RawLetter (ι : Type) := ((ι → ℝ) × ℝ) × (ℝ × (ι → ℝ))
abbrev Letter (ι : Type) := RawLetter ι × (ι → ℝ)

abbrev relayLaw (ι : Type) [Fintype ι] := Measure.pi fun _ : ι => gaussianReal 0 1

abbrev rawLetterLaw (ι : Type) [Fintype ι] : Measure (RawLetter ι) :=
  ((relayLaw ι).prod (gaussianReal 0 1)).prod ((gaussianReal 0 1).prod (relayLaw ι))

abbrev letterLaw (ι : Type) [Fintype ι] : Measure (Letter ι) :=
  (rawLetterLaw ι).prod (relayLaw ι)

abbrev ScalarInput (ι : Type) := ℝ × (ι → ℝ) × (ι → ℝ) × ℝ

variable {ι : Type} [Fintype ι] (H : FullRelayChannel ι)

/-- The relay stores the reproduction after subtracting its known self input. -/
def scalarResidual (w : RawLetter ι) (i : ι) : ℝ :=
  (H.source i : ℝ) * w.2.1 + (∑ k, (H.gain i k : ℝ) * w.2.2 k) + w.1.1 i -
    (H.gain i i : ℝ) * w.2.2 i

def scalarInput (w : Letter ι) : ScalarInput ι :=
  (w.1.2.1, w.1.2.2, fun i => scalarResidual H w.1 i + w.2 i,
    (H.direct : ℝ) * w.1.2.1 + (∑ i, (H.sink i : ℝ) * w.1.2.2 i) + w.1.1.2)

theorem measurable_scalarInput : Measurable (scalarInput H) := by
  unfold scalarInput scalarResidual
  fun_prop

end Networks.NoisyTrajectory
