import Networks.EnumEffective
import Networks.EnumSyntaxBy

/-! The numerical test accepts input in any enumeration of the receiving nodes. -/
noncomputable section
namespace Networks.Enum.Table

open Capacity ProbabilityTheory

variable {ι : Type} [Fintype ι]

private def indexedMass (b : ℕ) (r : Table) : ℝ :=
  (∑ a : Fin r.N, ∏ i : Fin b, ∏ j : Fin r.n,
    (gaussianReal 0 1).real (Set.Ico ((r.lo a.val i.val j.val).val : ℝ)
      ((r.hi a.val i.val j.val).val : ℝ))) / (r.m : ℝ)

private theorem indexedMass_eq (d : Net) (e : Option ι ≃ Fin d.1) (r : Table) :
    mass r.m (pathsBy d e r) = indexedMass d.1 r := by
  unfold mass indexedMass
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact e.prod_comp (fun i => ∏ j : Fin r.n,
    (gaussianReal 0 1).real (Set.Ico ((r.lo a.val i.val j.val).val : ℝ)
      ((r.hi a.val i.val j.val).val : ℝ)))

/-- The order of the rows of the Gaussian noise table does not affect its mass. -/
theorem mass_pathsBy (d : Net) (e : Option ι ≃ Fin d.1) (r : Table) :
    mass r.m (pathsBy d e r) = mass r.m (paths ι r) := by
  have hc : Fintype.card (Option ι) = d.1 := by simpa using Fintype.card_congr e
  rw [indexedMass_eq d e r, ← hc]
  exact (indexedMass_eq (Fintype.card (Option ι),0,[]) (nodeEquiv ι) r).symm

theorem massTestRaw_iff_by (d : Net) (e : Option ι ≃ Fin d.1) (r : Table) (t : QCode) :
    (∃ k, massTestRaw d.1 (r,t,k) = true) ↔
      1 - (t.val : ℝ) < mass r.m (pathsBy d e r) := by
  have hc : Fintype.card (Option ι) = d.1 := by simpa using Fintype.card_congr e
  rw [mass_pathsBy d e r, ← hc]
  exact massTest_iff ι r t

end Networks.Enum.Table
