import Networks.ExactFiniteFlow
import Networks.ExactIncrementFinite

/-! Finite total correlation of the observation law under average power. -/

noncomputable section

namespace Networks.Exact.Phys

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)

theorem finiteTC (hp : (channel H G g).average c) : FiniteTC H G g c :=
  finiteTC_of_gates H G g c hp (actual_gate_tc_finite H G g c hp)

end Networks.Exact.Phys
