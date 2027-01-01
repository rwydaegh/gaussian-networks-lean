import Networks.Results
import Networks.MatrixTheorem
import Networks.HeatFinalReduction

namespace Networks.Manuscript

theorem matrix_instance : MatrixInstance := MatrixSample.grid

/-- All three conclusions use the same local Gaussian estimate. -/
theorem of_replacement (h : Heat.ReplacementEstimates) :
    RangeTheorem ∧ ScalarRange ∧ ApproximationTheorem :=
  results_of_local (Heat.localEstimates_of_replacement h) matrix_instance

end Networks.Manuscript

#print axioms Networks.Manuscript.matrix_instance
#print axioms Networks.Manuscript.of_replacement
