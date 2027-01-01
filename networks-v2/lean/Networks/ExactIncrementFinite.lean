import Networks.ExactIncrement
import Networks.ExactBoundaryGate

/-! Finiteness of the actual gate total correlation under the power budget. -/

noncomputable section

namespace Networks.Exact.Phys

open Accounting
open scoped ENNReal

theorem actual_gate_tc_finite {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k))
    (g : ℚ) (c : RelayCode (Node k (Fin k)) n) (hp : (channel H G g).average c) :
    KL.tc (law H G g c) gates ≠ ∞ :=
  (compare_gate_tc H G g c hp (gate_tc_finite H G g c hp)).1

end Networks.Exact.Phys
