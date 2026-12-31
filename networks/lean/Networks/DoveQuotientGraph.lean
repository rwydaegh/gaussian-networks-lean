import Networks.DoveQuotient
import Networks.GraphInput

/-! A finite question test becomes its exact algebraic relations in the error quotient. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Networks.Dove

open Networks.Graph Expansion.Projection
open Capacity.Edge

variable {I Q V : Type*} [Fintype Q] [Fintype V] {n : I → ℕ}
variable (S : QuestionTest Q V) (F : ∀ i, V → Assignment (Fin (n i)))

/-- Scale converting the square root of the normalized graph defect to Frobenius error. -/
def graphScale (i : I) : ℝ :=
  Real.sqrt (n i) * Real.sqrt (S.defect (F i))

theorem graphScale_nonneg (i : I) : 0 ≤ graphScale S F i :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The bounded family representing one occurrence. -/
def graphRep (v : V) : BoundedFamily n :=
  boundedProjection (fun i => (F i v).val) (fun i => (F i v).property)

omit [Fintype V] in
@[simp] theorem graphRep_atIndex (v : V) (i : I) :
    (graphRep F v).atIndex i = (F i v).val := rfl

/-- The class of an occurrence projection from an arbitrary family of graph assignments. -/
def graphProjection (v : V) : ErrorQuotient n (graphScale S F) (graphScale_nonneg S F) :=
  quotientMap (graphScale S F) (graphScale_nonneg S F) (graphRep F v)

@[simp] theorem graphProjection_star (v : V) :
    star (graphProjection S F v) = graphProjection S F v :=
  quotientProjection_star _ _ _ _

@[simp] theorem graphProjection_mul_self (v : V) :
    graphProjection S F v * graphProjection S F v = graphProjection S F v :=
  quotientProjection_mul_self _ _ _ _

theorem graphProjection_partition (q : Q) :
    ∑ v ∈ S.occurrences q, graphProjection S F v = 1 := by
  unfold graphProjection
  rw [← map_sum, ← map_one (quotientMap (graphScale S F) (graphScale_nonneg S F)),
    quotientMap_eq_iff]
  refine ⟨1, zero_le_one, fun i => ?_⟩
  have hs : sqNorm ((∑ v ∈ S.occurrences q, (F i v).val) - 1) ≤ S.defect (F i) :=
    (Finset.single_le_sum (fun j _ => sqNorm_nonneg
      ((∑ v ∈ S.occurrences j, (F i v).val) - 1)) (Finset.mem_univ q)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => overlap_nonneg _ _))
  simp only [one_mul]
  change ‖familyEval i (∑ v ∈ S.occurrences q, graphRep F v) - familyEval i 1‖ ≤ _
  rw [map_sum, map_one]
  simpa only [familyEval_apply, graphRep_atIndex, graphScale] using
    frobenius_norm_le_scaled_of_sqNorm_le (S.defect_nonneg (F i)) hs

theorem graphProjection_forbidden (e : V × V) (he : e ∈ S.forbidden) :
    graphProjection S F e.1 * graphProjection S F e.2 = 0 := by
  unfold graphProjection
  rw [← map_mul, ← map_zero (quotientMap (graphScale S F) (graphScale_nonneg S F)),
    quotientMap_eq_iff]
  refine ⟨1, zero_le_one, fun i => ?_⟩
  have hpart : 0 ≤ ∑ q : Q, sqNorm ((∑ v ∈ S.occurrences q, (F i v).val) - 1) :=
    Finset.sum_nonneg fun _ _ => sqNorm_nonneg _
  have hedge : overlap (F i e.1) (F i e.2) ≤
      ∑ a ∈ S.forbidden, overlap (F i a.1) (F i a.2) :=
    Finset.single_le_sum (fun a _ => overlap_nonneg (F i a.1) (F i a.2)) he
  have hs : overlap (F i e.1) (F i e.2) ≤ S.defect (F i) := by
    unfold QuestionTest.defect
    exact hedge.trans (le_add_of_nonneg_left hpart)
  rw [overlap_eq] at hs
  change ‖(F i e.1).val * (F i e.2).val - 0‖ ≤ 1 * graphScale S F i
  simp only [sub_zero, one_mul]
  exact frobenius_norm_le_scaled_of_sqNorm_le (S.defect_nonneg (F i)) hs

#print axioms graphProjection_partition
#print axioms graphProjection_forbidden

end Networks.Dove
