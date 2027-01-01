import Networks.GameTables
import Capacity.EffectivePlanes
import Capacity.LayoutPorts
import Capacity.LayoutSerialization
import Capacity.CheckedSOS
import Capacity.LINBridge

/-! Compose the checked expansion certificate with the finite game theorem. -/

namespace Networks.Game
open Capacity GameLoss
open Nat.Partrec (Code)

/-- The gap and alphabet do not depend on either the code or the dimension. -/
theorem effective : Nonempty Family := by
  obtain ⟨v,hv,F,hF⟩ := LIN.effective_games
  obtain ⟨B, ⟨b⟩⟩ := CheckedSOS.certificate.effective_expansion
  obtain ⟨u⟩ := FiniteGames.tableAccess_of_encode F hF
  obtain ⟨p⟩ := u.ports b
  let a := GameAccess.ofPortAccess p
  have hκ : (0 : ℝ) < 1 / 3 := by norm_num
  refine ⟨{
    count := count (F.ports B)
    tests := tests a
    access := tables a
    positive := ?_
    degree := fun e => degree_bound _ _
    gap := gap (1 / 3) v / ((12 : ℕ) + 1 : ℝ)
    gap_pos := div_pos (GameLoss.gap_pos hκ hv) (by norm_num)
    yes := ?_
    no := ?_
  }⟩
  · intro e
    let P := F.ports B (number e)
    exact Fintype.card_pos_iff.mpr ⟨P.game.port (⟨0,P.tests_pos⟩, false)⟩
  · intro e he
    exact packing_yes (F.ports B (number e)) (a.index (number e)) (F.yes (number e) he)
  · intro e he k hk Q hQ
    exact packing_no (F.ports B (number e)) (a.index (number e)) hκ hv (F.no (number e) he) hk Q hQ

end Networks.Game

#print axioms Networks.Game.effective
