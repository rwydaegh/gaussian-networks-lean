import Networks.TheoremOne
import Networks.TheoremTwo

/-! Joint formalization of the two main results and the scalar corollary. -/

namespace Networks.Manuscript

theorem main : RangeTheorem ∧ ScalarRange ∧ ApproximationTheorem :=
  ⟨capacity_range, scalar_range, approximation⟩

end Networks.Manuscript

#print axioms Networks.Heat.comparison
#print axioms Networks.Manuscript.main
