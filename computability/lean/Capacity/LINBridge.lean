import Capacity.LINFinite
import Capacity.LINSampler

/-! Xu's halting gap in the finite-game format used by the channel reduction. -/

namespace Capacity.LIN

theorem effective_games :
    ∃ v : ℝ, 0 < v ∧ ∃ F : FiniteGames 16 v, Computable fun c => (F.game c).encode := by
  obtain ⟨s, _, _, hs, he, hy, hn⟩ := effective_sampler
  exact ⟨(1 - s) / 2, half_pos (sub_pos.mpr hs), finite_games_of_sampler he hy hn⟩

end Capacity.LIN
