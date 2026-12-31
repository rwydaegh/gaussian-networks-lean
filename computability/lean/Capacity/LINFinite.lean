import Capacity.LINAccess
import Capacity.LINSolution
import Capacity.LINSound

/-! A computable list of uniform tests with a fixed alphabet of 16 answers. -/

namespace Capacity.LIN

open LinearTest
open Nat.Partrec (Code)

theorem sampler_perfect (S : Canon.Sampler) (h : Game.attained S.game) :
    (schedule S).game.Perfect := by
  obtain ⟨k, hk, P, Q, hp, hq, ht, hu, hz⟩ := padded_solution S.four h
  refine (schedule S).perfect hk P Q hp hq ht hu ?_
  intro t i a b
  exact hz (row S t) ⟨(Flat.bitsEquiv S.tape).symm t, rfl⟩ (slot S (row S t) i) a b

theorem finite_games_of_sampler {s : ℝ} {S : Code → Canon.Sampler} (he : Canon.Effective S)
    (hy : ∀ c : Code, (c.eval 0).Dom → Game.attained (S c).game)
    (hn : ∀ c : Code, ¬ (c.eval 0).Dom → Game.value (S c).game ≤ s) :
    ∃ F : FiniteGames 16 ((1 - s) / 2), Computable fun c => (F.game c).encode :=
  ⟨⟨fun c => (schedule (S c)).game, fun c hc => sampler_perfect (S c) (hy c hc),
    fun c hc => sampler_sound (S c) (hn c hc)⟩, sampler_encode he⟩

end Capacity.LIN
