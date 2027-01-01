import Capacity.SOSBasis
import Capacity.SOSRawData

namespace Capacity.SOSRaw

open Capacity.SOSBasis (b bi bi_eq)
open Capacity.SOSMatrix (ofSL eq_of_beq)

private theorem raw_check : ∀ i : Fin 121, (raw i.val == ofSL (b i)) = true := by
  decide

private theorem rawInv_check : ∀ i : Fin 121, (rawInv i.val == ofSL (bi i)) = true := by
  decide

theorem raw_eq (i : Fin 121) : raw i.val = ofSL (b i) :=
  eq_of_beq _ _ (raw_check i)

theorem rawInv_eq (i : Fin 121) : rawInv i.val = ofSL ((b i)⁻¹) := by
  rw [← bi_eq]
  exact eq_of_beq _ _ (rawInv_check i)

end Capacity.SOSRaw
