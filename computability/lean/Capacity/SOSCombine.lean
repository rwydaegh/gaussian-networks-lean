import Capacity.SOSBasis
import Capacity.SOSQuad
import Capacity.SOSSigned

/-! Assembly of the rational group-ring certificate from the packed columns. -/
namespace Capacity.SOSCombine

open scoped BigOperators MonoidAlgebra
open SLGenerators
open MonoidAlgebra (single singleAddHom)

/-- The numerator of a residual coefficient before grouping equal products. -/
def weight (col : ℕ → SOSSigned.Col) (i j : ℕ) : ℤ :=
  (14641000000000000 * SOSQuad.lap i - (if i = 0 then 4106800500000000 else 0)) *
    SOSQuad.lap j - SOSSigned.dot (col i) (col j)

/-- The rational group-ring element represented by each row of the Gram factor. -/
noncomputable def witness (col : ℕ → SOSSigned.Col) :=
  SOSQuad.q SOSBasis.b (fun k i => SOSSigned.entry (col i.val) k)

private theorem weight_eq (col : ℕ → SOSSigned.Col)
    (hs : ∀ i : Fin 121, SOSSigned.small (col i.val) = true)
    (hg : ∀ i : Fin 121, ∀ k : Fin 112, SOSSigned.good (col i.val) k.val = true)
    (i j : Fin 121) :
    (weight col i.val j.val : ℚ) / 14641000000000000 =
      ((SOSQuad.lap i.val : ℚ) - (if i.val = 0 then (561 / 2000 : ℚ) else 0)) *
        (SOSQuad.lap j.val : ℚ) -
      ∑ k : Fin 112, SOSSigned.entry (col i.val) k * SOSSigned.entry (col j.val) k := by
  simp only [weight, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  rw [sub_div, SOSSigned.dot_eq _ _ (hs i) (hs j) (hg i) (hg j)]
  split_ifs <;> push_cast <;> ring

theorem combine (col : ℕ → SOSSigned.Col)
    (hs : ∀ i : Fin 121, SOSSigned.small (col i.val) = true)
    (hg : ∀ i : Fin 121, ∀ k : Fin 112, SOSSigned.good (col i.val) k.val = true) :
    SOSAlgebra.Certificate S (561 / 2000) Finset.univ (witness col)
      (∑ i : Fin 121, ∑ j : Fin 121, single ((SOSBasis.b i)⁻¹ * SOSBasis.b j)
        ((weight col i.val j.val : ℚ) / 14641000000000000)) := by
  rw [SOSAlgebra.Certificate, witness, SOSQuad.gram, SOSQuad.target SOSBasis.b SOSBasis.h0 SOSBasis.hs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weight_eq col hs hg i j]
  simp only [← MonoidAlgebra.singleAddHom_apply, ← map_add]
  exact congrArg (singleAddHom ((SOSBasis.b i)⁻¹ * SOSBasis.b j)) (by abel)

end Capacity.SOSCombine
