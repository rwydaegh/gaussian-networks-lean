import Networks.NoisyPackingScalar
import Networks.NoisyGaussianCutLaw

noncomputable section

namespace Networks.NoisyPacking

open NoisyTrajectory MeasureTheory ProbabilityTheory Letters.Channel NoisyCover NoisyScore FullRelayChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι)

/-- Every length-n cut score is a valid test for fresh codebook rows. -/
theorem normalized_score (n : ℕ) :
    Normalized (stdGaussian (Space n)) (fun i => gaussianCompressionLaw 0 (proposalVariance H i))
      (blockScore (score H)) :=
  normalized_blockScore (measurable_score H) (proposalVariance H)
    (fun S x => (lintegral_exp_score_splice H S x
      (measurePreserving_fst.comp (gaussianInput_partition_law S))).le)

end Networks.NoisyPacking
