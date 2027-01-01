import Capacity.Expanders
import Capacity.SOSBound
import Capacity.SOSCarry
import Capacity.SOSChecks

/-! A rational Netzer–Thom certificate for the twelve elementary matrices.

All arithmetic uses closed Lean terms. The two tables of basis matrices are
checked against the generators in `SOSRaw`. The finite checks in `SOSChecks`
certify the packing, the permutation and the transfers of coefficients
between equal basis products. The final norm bound allows duplicate products.
-/
namespace Capacity
namespace CheckedSOS

open SLGenerators SOSBasis SOSChecks SOSData SOSIter
open scoped MonoidAlgebra

abbrev Position := Fin 14641

private def reorder : Equiv.Perm Position where
  toFun i := ⟨order i.val, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨undo i.val, Nat.mod_lt _ (by decide)⟩
  left_inv i := Fin.ext (eq_of_beq ((allPairs_eq _).mp left_inv i))
  right_inv i := Fin.ext (eq_of_beq ((allPairs_eq _).mp right_inv i))

private def pairs : Position ≃ Fin 121 × Fin 121 :=
  reorder.trans (@finProdFinEquiv 121 121).symm

private def point (i : Position) : SLZ :=
  (b (pairs i).1)⁻¹ * b (pairs i).2

private def original (i : Position) : ℤ :=
  SOSCombine.weight col (pairs i).1.val (pairs i).2.val

private theorem point_eq (i : Position) :
    SOSMatrix.ofSL (point i) = SOSChecks.prod i.val := by
  rw [point, SOSMatrix.ofSL_mul, ← SOSRaw.rawInv_eq, ← SOSRaw.raw_eq]
  rfl

private theorem same_point (i : Position) (hi : flow i.val ≠ 0) :
    point i = point (SOSCarry.next i) := by
  have h := (allPairs_eq _).mp transfers i
  rw [adjacent, Bool.or_eq_true] at h
  apply SOSMatrix.ofSL_injective
  rw [point_eq, point_eq]
  exact SOSMatrix.eq_of_beq _ _ (h.resolve_left fun he => hi (eq_of_beq he))

private theorem reorder_sum :
    (∑ i : Fin 121, ∑ j : Fin 121, MonoidAlgebra.single ((b i)⁻¹ * b j)
      ((SOSCombine.weight col i.val j.val : ℚ) / 14641000000000000) : ℚ[SLZ]) =
    ∑ i : Position, MonoidAlgebra.single (point i) ((coeff i.val : ℚ) / 14641000000000000) := by
  let f (p : Fin 121 × Fin 121) := MonoidAlgebra.single ((b p.1)⁻¹ * b p.2)
    ((SOSCombine.weight col p.1.val p.2.val : ℚ) / 14641000000000000)
  calc
    _ = ∑ p, f p := (Fintype.sum_prod_type f).symm
    _ = ∑ i : Position, MonoidAlgebra.single (point i)
        ((original i : ℚ) / 14641000000000000) := (Equiv.sum_comp pairs f).symm
    _ = _ := SOSCarry.carry point original (fun i => flow i.val) SOSCarry.next
        14641000000000000 same_point

set_option maxRecDepth 10000 in
theorem certificate : NetzerThom := by
  have hsmall := (check_eq _ _).mp col_small
  have hgood := (check_eq _ _).mp col_good
  have hc := SOSCombine.combine col hsmall (fun i => (check_eq _ _).mp (hgood i))
  rw [reorder_sum] at hc
  refine ⟨SOSCombine.witness col, _, hc, ?_⟩
  refine SOSBound.bound point (fun i => coeff i.val) 14641000000000000
    (by norm_num) (fun i => word (pairs i).1 (pairs i).2) ?_ ?_
  · exact (sumPairs_eq coeff).symm.trans aug
  · rw [← sumPairs_eq (fun n => |coeff n|), mass]
    norm_num

end CheckedSOS
end Capacity
