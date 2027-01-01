import Networks.MatrixForbiddenMass

/-! Refine the word partition by the claim projection. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
open Matrix Networks.MatrixClock Networks.MatrixBlocks

namespace Networks.MatrixForbidden

variable {N : ℕ} {ω : Type*} [Fintype ω] [DecidableEq ω]

private def sector (E : Mat N) (b : Bool) : Mat N := if b then E else 1 - E

private theorem sector_projection (E : Mat N) (hE : Capacity.Edge.IsProjection E) (b : Bool) :
    Capacity.Edge.IsProjection (sector E b) := by
  cases b
  · exact Capacity.Edge.complement_projection E hE
  · exact hE

private theorem sector_mul (E : Mat N) (hE : Capacity.Edge.IsProjection E) {a b : Bool}
    (h : a ≠ b) : sector E a * sector E b = 0 := by
  cases a <;> cases b <;> simp_all [sector, mul_sub, sub_mul, hE.2]

private theorem sector_commute (E Y : Mat N) (h : E * Y = Y * E) (b : Bool) :
    sector E b * Y = Y * sector E b := by
  cases b <;> simp [sector, mul_sub, sub_mul, h]

/-- Joint blocks for the bits and the claim, indexed by a word and a flag. -/
def refineClaim (P : Partition ω (Fin N)) (E : Mat N) (hE : Capacity.Edge.IsProjection E)
    (hEP : ∀ u, E * P.proj u = P.proj u * E) : Partition (Bool × ω) (Fin N) where
  proj u := sector E u.1 * P.proj u.2
  isProjection u := projection_mul_of_commute (sector_projection E hE u.1) (P.isProjection u.2)
    (sector_commute E _ (hEP u.2) u.1)
  orthogonal u v huv := by
    calc
      _ = sector E u.1 * ((P.proj u.2 * sector E v.1) * P.proj v.2) := by
        simp only [Matrix.mul_assoc]
      _ = (sector E u.1 * sector E v.1) * (P.proj u.2 * P.proj v.2) := by
        rw [← sector_commute E _ (hEP u.2) v.1]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        by_cases h : u.2 = v.2
        · have hb : u.1 ≠ v.1 := fun hb => huv (Prod.ext hb h)
          rw [sector_mul E hE hb, Matrix.zero_mul]
        · rw [P.orthogonal _ _ h, Matrix.mul_zero]

omit [Fintype ω] in
@[simp]
theorem refineClaim_true (P : Partition ω (Fin N)) (E : Mat N)
    (hE : Capacity.Edge.IsProjection E) (hEP : ∀ u, E * P.proj u = P.proj u * E)
    (u : ω) : (refineClaim P E hE hEP).proj (true, u) = E * P.proj u := rfl

theorem refineClaim_unit (P : Partition ω (Fin N)) (E : Mat N)
    (hE : Capacity.Edge.IsProjection E) (hEP : ∀ u, E * P.proj u = P.proj u * E) :
    (refineClaim P E hE hEP).unit = P.unit := by
  change (∑ u : Bool × ω, sector E u.1 * P.proj u.2) = P.unit
  rw [Fintype.sum_prod_type]
  simp [sector, ← Matrix.mul_sum, ← Matrix.add_mul, Partition.unit, Partition.select]

omit [Fintype ω] in
theorem refineClaim_flag (P : Partition ω (Fin N)) (E : Mat N)
    (hE : Capacity.Edge.IsProjection E) (hEP : ∀ u, E * P.proj u = P.proj u * E)
    (u : Bool × ω) :
    E * (refineClaim P E hE hEP).proj u =
      bitScalar u.1 • (refineClaim P E hE hEP).proj u := by
  rcases u with ⟨b,u⟩
  have hh : E * sector E b = bitScalar b • sector E b := by
    cases b <;> simp [sector, bitScalar, mul_sub, hE.2]
  change E * (sector E b * P.proj u) = _
  rw [← Matrix.mul_assoc, hh, Matrix.smul_mul]
  rfl

omit [Fintype ω] in
theorem refineClaim_bit (P : Partition ω (Fin N)) (E X : Mat N)
    (hE : Capacity.Edge.IsProjection E) (hEP : ∀ u, E * P.proj u = P.proj u * E)
    (hEX : E * X = X * E) (b : ω → Bool)
    (hX : ∀ u, X * P.proj u = bitScalar (b u) • P.proj u) (u : Bool × ω) :
    X * (refineClaim P E hE hEP).proj u =
      bitScalar (b u.2) • (refineClaim P E hE hEP).proj u := by
  change X * (sector E u.1 * P.proj u.2) = _
  rw [← Matrix.mul_assoc, ← sector_commute E X hEX, Matrix.mul_assoc, hX, Matrix.mul_smul]
  rfl

omit [Fintype ω] [DecidableEq ω] in
theorem select_commute (P : Partition ω (Fin N)) (F : Finset ω) (E : Mat N)
    (hEP : ∀ u, E * P.proj u = P.proj u * E) : P.select F * E = E * P.select F := by
  simp only [Partition.select, Matrix.sum_mul, Matrix.mul_sum, hEP]

end Networks.MatrixForbidden
