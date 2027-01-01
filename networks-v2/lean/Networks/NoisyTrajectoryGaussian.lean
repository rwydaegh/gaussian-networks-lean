import Networks.NoisyTrajectoryCoords
import Networks.NoisyCoverSpace

noncomputable section

namespace Networks.NoisyTrajectory

open Letters.Channel MeasureTheory ProbabilityTheory NoisyCode NoisyPacking NoisyCover
open scoped ENNReal NNReal Classical

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {n b m : ℕ} (H : FullRelayChannel ι)

def density (v : ι → ℝ≥0) (n : ℕ) : Density ι n :=
  fun i p => gaussianCompressionDensity (v i) p.2.1 p.2.2

omit [Fintype ι] in
theorem measurable_density (v : ι → ℝ≥0) (n : ℕ) (i : ι) :
    Measurable (density v n i) :=
  measurable_gaussianCompressionDensity _ (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)

abbrev proposal (v : ι → ℝ≥0) (n : ℕ) (i : ι) :=
  gaussianCompressionLaw (0 : Space n) (v i)

def gaussianError (v : ι → ℝ≥0) (c : ι → ℝ≥0∞) (L : ι → ℕ) (n : ℕ) :=
  coverError (rawLaw (standard n)) (fun _ => standard n) (localDensity H (density v n)) c
    (test H) (fun i => L i + 1)

theorem gaussian_le (T : Rule ι b n) (a : Fin (m+1))
    {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) {c : ι → ℝ≥0∞} (hc : ∀ i, 1 ≤ c i)
    (hf : ∀ i, c i ≠ ∞)
    (hmark : ∀ j i, T.mark j i = rejectionMark (density := fun _ => density v n) (fun _ => c) j i)
    {A : Set (Fin (b+1) → ScoreInput ι n)} (hA : MeasurableSet A) :
    sampleLaw L b m (standard n) (proposal v n) (trueInput H T a ⁻¹' A) ≤
      (Measure.pi fun _ : Fin (b+1) => gaussianTarget H n) A +
      (↑(b+1 : ℕ) : ℝ≥0∞) * gaussianError H v c L n := by
  refine trueInput_le H T a _ _ _ _ (measurable_density v n) hc hf (measurable_test H) ?_ hmark hA
  intro i
  filter_upwards with u
  exact (gaussianCompressionLaw_test_channel (observe H u i)).trans
    (gaussianCompressionLaw_withDensity (hv i) (observe H u i)).symm

end Networks.NoisyTrajectory
