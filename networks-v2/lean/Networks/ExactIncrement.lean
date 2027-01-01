import Networks.ExactIncrementCore
import Networks.ExactIncrementProfile

/-! The increment premise of the exact network converse. -/

noncomputable section

namespace Networks.Exact.Phys

open MeasureTheory
open Accounting
open scoped ENNReal

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c

theorem observation_increment (hn : 0 < (n : ℝ)) (hp : (N).average c)
    (hf : FiniteTC H G g c) :
    total (KL.profile (law H G g c) (marginal H G g c) hn hf) -
      KL.rate (gateLaw H G g c) n gates ≤ givenY c.baseLaw G.l (tx .X) (tx .Y) := by
  have hg := KL.tc_finite (gateLaw H G g c) (gate_finiteTC H G g c hf) gates
  have hi := (compare_gate_tc H G g c hp hg).2
  rw [profile_total_eq_rate H G g c hn hf]
  unfold KL.rate givenY
  rw [← sub_div]
  exact div_le_div_of_nonneg_right hi hn.le

end Networks.Exact.Phys
