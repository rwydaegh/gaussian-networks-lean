import Networks.NoisyGaussianNetwork
import Networks.NoisyTrajectoryLetters

/-! Read independent scalar Gaussian vectors in cut coordinates. -/

noncomputable section

namespace Networks.FullRelayChannel

open MeasureTheory ProbabilityTheory Matrix
open Letters.Channel (Space)
open NoisyTrajectory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev GaussianInside (S : Finset ι) := {i : ι // i ∈ S}
abbrev GaussianOutside (S : Finset ι) := {i : ι // i ∉ S}
abbrev gaussianUnit (d : ℕ) := multivariateGaussian (0 : Space d) 1
abbrev gaussianIndices (α : Type) [Fintype α] : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm

def gaussianGather {α : Type} [Fintype α] (v : α → ℝ) : Space (Fintype.card α) :=
  WithLp.toLp 2 (v ∘ gaussianIndices α)

/-- The source and inside relay inputs use the crossing matrix's column order. -/
def gaussianInputCut (S : Finset ι) (xs : ℝ) (x : ι → ℝ) : Space (Fintype.card (CutIndex.Input S)) :=
  gaussianGather (fun i : CutIndex.Input S => i.elim xs fun j => x j.val)

/-- The conditioning inputs outside the cut, with no destination input. -/
def gaussianInputOther (S : Finset ι) (x : ι → ℝ) : Space (Fintype.card (GaussianOutside S)) :=
  gaussianGather (fun i : GaussianOutside S => x i.val)

/-- The raw destination and outside relay observations use the crossing
    matrix's row order. -/
def gaussianOutsideObs (S : Finset ι) (yd : ℝ) (y : ι → ℝ) : Space (Fintype.card (CutIndex.Output S)) :=
  gaussianGather (fun i : CutIndex.Output S => i.elim yd fun j => y j.val)

/-- The relay coordinates on the inside. -/
def gaussianInsideObs (S : Finset ι) (y : ι → ℝ) : Space (Fintype.card (GaussianInside S)) :=
  gaussianGather (fun i : GaussianInside S => y i.val)

end Networks.FullRelayChannel
