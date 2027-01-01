import Networks.Manuscript
import Networks.PackingBody
import Networks.ICSumDegrees
import Networks.ICSumUniform
import Networks.NoUniformNats
import Networks.EnumNetwork

namespace Networks.Manuscript
open Networks.Range

def ScalarRange : Prop :=
  (∀ (ι : Type) [Fintype ι] (H : ScalarIC ι), (∀ i, H.power i = 1) →
    ∀ u : ℝ, UnitScale u → H.sumCapacity = H.averageSumCapacity ∧
      0 ≤ H.sumCapacity / u ∧ LeftCE (H.sumCapacity / u)) ∧
  ∃ n : ℕ, 0 < n ∧ ∀ u : ℝ, UnitScale u → ∀ A : ℝ,
    (0 ≤ A ∧ LeftCE A) ↔ ∃ H : ScalarIC (Fin n), (∀ i, H.power i = 1) ∧
      H.sumCapacity / u = A ∧ H.averageSumCapacity / u = A

/-- The variables and equations must be independent of the target. -/
def MatrixInstance : Prop :=
  ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (S : MatrixBody.System 9 V J),
    S.Realizes programBody9

theorem packed_of_matrix (mat : MatrixInstance) : Price.PackedBody programBody9 := by
  obtain ⟨V,J,hV,hJ,S,hs⟩ := mat
  classical
  exact S.packedBody_of_realizes hs

theorem classifications (heat : Heat.Comparison) (mat : MatrixInstance) :
    RangeTheorem ∧ ScalarRange := by
  have hp := packed_of_matrix mat
  exact ⟨range_of_packed heat hp, fun _ _ H h u hu => ICSum.enumeration H h u hu,
    ICSum.fixed_users heat hp⟩

/-- The extra direct link remains zero on the fixed hard graph. -/
theorem halting_channel (heat : Heat.Comparison) (mat : MatrixInstance) :
    ∃ k : ℕ, 0 < k ∧ ∃ w : Wiring (ExactNode k),
      ∃ H : FullRelayChannel (ExactNode k), H.direct = 0 ∧ w.Fits H.toRelayChannel ∧
      H.capacity / Real.log 2 = digitSum quarterWeights Halts ∧
      H.averageCapacity / Real.log 2 = digitSum quarterWeights Halts ∧
      ¬ IsComputableReal (H.averageCapacity / Real.log 2) ∧
      HasRealDegree (H.capacity / Real.log 2) (setOracle Halts) ∧
      HasRealDegree (H.averageCapacity / Real.log 2) (setOracle Halts) :=
  (classifications heat mat).1.1.halting

end Networks.Manuscript

#print axioms Networks.Manuscript.classifications
#print axioms Networks.Manuscript.halting_channel

