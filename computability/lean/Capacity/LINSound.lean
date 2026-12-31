import Capacity.LINGame
import Capacity.LINBell
import Capacity.LINWin
import Capacity.LINAverages

/-! Any real measurements on the padded questions yield a legal quantum
strategy in Xu's game, with exactly twice the normalized loss. -/

noncomputable section
namespace Capacity.LIN

open LinearTest Matrix
open scoped BigOperators

private def regroup {k : ℕ} {X : Type} [Fintype X] [DecidableEq X] (f : Fin 16 → X)
    (A : Fin 16 → Matrix (Fin k) (Fin k) ℝ)
    (ha : ∀ a, (A a).PosSemidef) (ht : ∑ a, A a = 1) : Game.POVM (Fin k) X :=
  liftPOVM (coarse f A) (coarse_pos f A ha) (coarse_total f A ht)

private theorem loss_eq {k : ℕ} [NeZero k] {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : Fin 16 → X) (g : Fin 16 → Y)
    (A B : Fin 16 → Matrix (Fin k) (Fin k) ℝ)
    (ha : ∀ a, (A a).PosSemidef) (hb : ∀ b, (B b).PosSemidef)
    (ht : ∑ a, A a = 1) (hu : ∑ b, B b = 1) (p : X → Y → Bool) :
    (∑ ab ∈ Finset.univ.filter (fun ab : Fin 16 × Fin 16 => p (f ab.1) (g ab.2) = false),
      (A ab.1 * B ab.2).trace) =
      (k : ℝ) - (k : ℝ) * Game.win (Game.bell (Fin k))
        (regroup f A ha ht) (regroup g B hb hu) p := by
  rw [coarse_loss f g A B ht hu p]
  simp only [regroup, Game.win, bell_lift, Finset.mul_sum]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  simp only [mul_ite, mul_zero, mul_div_cancel₀ _ hk]

variable (S : Canon.Sampler)

private def trial (U : Game.Strategy S.game) (t : Fin S.tape → Bool) (i : Fin 4) : ℝ :=
  let r := S.game.draw t
  let j := slot S r i
  Game.win U.state (U.alice r) (U.bob (S.game.port r j)) (Game.accepts (G := S.game) r j)

private theorem score_eq (U : Game.Strategy S.game) :
    Game.score U = 𝔼 t, 𝔼 i, trial S U t i := by
  have ha (r : Fin S.game.rows) : S.game.arity r = 1 ∨ S.game.arity r = 4 := by
    change S.ar r.val = 1 ∨ S.ar r.val = 4
    unfold Canon.Sampler.ar
    split <;> simp
  unfold Game.score
  apply Finset.expect_congr rfl
  intro t _
  exact arity_expect (ha _) (fun j => Game.win U.state (U.alice (S.game.draw t))
    (U.bob (S.game.port (S.game.draw t) j)) (Game.accepts (G := S.game) (S.game.draw t) j))

theorem sampler_sound {s : ℝ} (h : Game.value S.game ≤ s) :
    (schedule S).game.Sound ((1 - s) / 2) := by
  intro k hk E he ht
  let _ : NeZero k := ⟨hk.ne'⟩
  let L : Fin S.game.rows → (schedule S).Q := (schedule S).left
  let R : Fin S.game.vars → (schedule S).Q := (schedule S).right
  let U : Game.Strategy S.game := {
    aliceDim := k, bobDim := k, alicePos := hk, bobPos := hk
    state := Game.bell (Fin k)
    alice r := regroup (answer S r) (E (L r)) (he _) (ht _)
    bob j := regroup bit (E (R j)) (he _) (ht _) }
  have hv := Game.value_le.mp h U
  rw [score_eq S] at hv
  refine le_trans (show (1 - s) / 2 ≤ (1 - 𝔼 t, 𝔼 i, trial S U t i) / 2 by linarith) ?_
  rw [← average_loss hk (Flat.bitsEquiv S.tape) (schedule S).pos (trial S U),
    (schedule S).total, Fintype.card_fin, Fintype.card_fin]
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  exact (loss_eq (answer S (row S t)) bit (E (L (row S t)))
    (E (R (S.game.port (row S t) (slot S (row S t) i)))) (he _) (he _) (ht _) (ht _)
    (Game.accepts (G := S.game) (row S t) (slot S (row S t) i))).symm

end Capacity.LIN
