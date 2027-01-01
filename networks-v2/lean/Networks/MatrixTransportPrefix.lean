import Networks.MatrixBlocks
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Prefix projections formed by grouping all extensions and taking two copies. -/

noncomputable section

open scoped BigOperators Matrix
open Matrix Networks.MatrixBlocks Capacity.Edge

namespace Networks.MatrixTransport

variable {ι α ξ n : Type*} [Fintype ι] [Fintype α] [Fintype ξ] [Fintype n]
variable [DecidableEq ξ]

private def extensions (e : ι × α ≃ ξ) (u : ι) : α ↪ ξ :=
  ⟨fun a => e (u, a), fun _ _ h => congrArg Prod.snd (e.injective h)⟩

omit [Fintype ι] [Fintype ξ] in
/-- Group the extension projections by their common prefix. -/
def prefixPartition (Q : Partition ξ n) (e : ι × α ≃ ξ) : Partition ι n where
  proj u := ∑ a, Q.proj (e (u, a))
  isProjection u := by
    have h := Q.select_isProjection (Finset.univ.map (extensions e u))
    rw [Partition.select, Finset.sum_map] at h
    exact h
  orthogonal u v huv := by
    simp only [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    exact Q.orthogonal _ _ (fun h => huv (congrArg Prod.fst (e.injective h)))

omit [Fintype ι] in
/-- The trace of a grouped projection is the sum of its extension traces. -/
theorem prefix_trace (Q : Partition ξ n) (e : ι × α ≃ ξ) (u : ι) :
    ((prefixPartition Q e).proj u).trace = ∑ a, (Q.proj (e (u, a))).trace := by
  simp only [prefixPartition, trace_sum]

/-- Grouping the extensions leaves the support projection unchanged. -/
theorem prefix_unit (Q : Partition ξ n) (e : ι × α ≃ ξ) :
    (prefixPartition Q e).unit = Q.unit := by
  simp only [Partition.unit, Partition.select, prefixPartition]
  calc
    _ = ∑ x : ι × α, Q.proj (e x) := (Fintype.sum_prod_type (fun x => Q.proj (e x))).symm
    _ = _ := e.sum_comp Q.proj

omit [Fintype ι] in
/-- Take the same partition on two external copies of the coordinate space. -/
def doublePartition (P : Partition ι n) : Partition ι (n ⊕ n) where
  proj u := fromBlocks (P.proj u) 0 0 (P.proj u)
  isProjection u := by
    constructor
    · simp only [fromBlocks_transpose, transpose_zero, P.proj_transpose]
    · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
        P.proj_idem]
  orthogonal u v huv := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      P.orthogonal u v huv, fromBlocks_zero]

omit [Fintype ι] in
/-- The trace doubles on the two external copies. -/
theorem double_trace (P : Partition ι n) (u : ι) :
    ((doublePartition P).proj u).trace = 2 * (P.proj u).trace := by
  rw [two_mul]
  simp only [doublePartition, trace, diag_apply, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₂₂]

/-- The support doubles as a block diagonal projection. -/
theorem double_unit (P : Partition ι n) :
    (doublePartition P).unit = fromBlocks P.unit 0 0 P.unit := by
  ext (i | i) (j | j) <;>
    simp [Partition.unit, Partition.select, doublePartition, Matrix.sum_apply]

end Networks.MatrixTransport
