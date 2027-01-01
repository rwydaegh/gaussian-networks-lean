import Networks.NoisyPackingBook
import Networks.NoisyTrajectoryLetters

/-! Score of a length-n candidate in the scalar Gaussian model. -/

noncomputable section

namespace Networks.NoisyPacking

open MeasureTheory NoisyCode NoisyTrajectory Letters.Channel
open scoped ENNReal Classical

variable {ι : Type} {n : ℕ}

def coord (x : ScoreInput ι n) (j : Fin n) : ScalarInput ι :=
  (x.1 j, fun i => x.2.1 i j, fun i => x.2.2.1 i j, x.2.2.2 j)

def blockScore (f : Finset ι → ScalarInput ι → ℝ) (S : Finset ι) (x : ScoreInput ι n) : ℝ :=
  ∑ j, f S (coord x j)

theorem measurable_coord (j : Fin n) :
    Measurable (fun x : ScoreInput ι n => coord x j) := by
  unfold coord
  fun_prop

theorem measurable_blockScore {f : Finset ι → ScalarInput ι → ℝ}
    (hf : ∀ S, Measurable (f S)) (S : Finset ι) :
    Measurable (blockScore (n := n) f S) :=
  Finset.measurable_fun_sum _ fun j _ => (hf S).comp (measurable_coord j)

end Networks.NoisyPacking
