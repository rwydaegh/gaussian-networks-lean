import Capacity.GameFamily

/-! Uniform access to the game and action tables, and intermediate port,
site and signed adjacency data. Access outside the stated ranges is free. -/

noncomputable section
namespace Capacity
open Nat.Partrec (Code)
open scoped Classical

variable {A d s : ℕ} {κ value : ℝ}

structure TableAccess (F : FiniteGames A value) where
  questions_comp : Computable (fun c => (F.game c).questions)
  tests_comp : Computable (fun c => (F.game c).tests)
  question : Code × ℕ × Bool → ℕ
  losing : Code × ℕ × ℕ × ℕ → Bool
  question_comp : Computable question
  losing_comp : Computable losing
  question_eq : ∀ c (t : Fin (F.game c).tests) b,
    question (c, t.val, b) = ((F.game c).question (t, b)).val
  losing_eq : ∀ c (t : Fin (F.game c).tests) (a b : Fin A),
    losing (c, t.val, a.val, b.val) = decide ((a,b) ∈ (F.game c).losing t)

structure ExpansionAccess (B : ∀ n : ℕ, 0 < n → Expansion d κ n) where
  copies : ℕ → ℕ
  step : ℕ × ℕ × ℕ → ℕ
  copies_comp : Computable copies
  step_comp : Computable step
  copies_eq : ∀ n h, copies n = (B n h).copies
  step_eq : ∀ n h (g : Fin d) (u : Fin (B n h).copies),
    step (n, g.val, u.val) = ((B n h).step g u).val

structure RepetitionAccess (R : ∀ n : ℕ, 0 < n → Repetition s n κ) where
  size : ℕ → ℕ
  gen : ∀ n h, Fin s ≃ (R n h).S
  step : ℕ × ℕ × ℕ → ℕ
  size_comp : Computable size
  step_comp : Computable step
  size_eq : ∀ n h, size n = (R n h).r
  step_eq : ∀ n h (g : Fin s) (u : Fin (R n h).r),
    step (n, g.val, u.val) = ((R n h).ρ (gen n h g) u).val

structure PortAccess (P : Code → PortData A d κ) where
  questions_comp : Computable (fun c => (P c).questions)
  tests_comp : Computable (fun c => (P c).tests)
  copies : Code × ℕ → ℕ
  port : Code × ℕ × Bool → ℕ × ℕ
  step : Code × ℕ × ℕ × ℕ → ℕ
  losing : Code × ℕ × ℕ × ℕ → Bool
  copies_comp : Computable copies
  port_comp : Computable port
  step_comp : Computable step
  losing_comp : Computable losing
  copies_eq : ∀ c (x : (P c).X), copies (c, x.val) = (P c).copies x
  port_eq : ∀ c (t : (P c).T) b, port (c, t.val, b) =
    (((P c).game.port (t,b)).1.val, ((P c).game.port (t,b)).2.val)
  step_eq : ∀ c (g : Fin d) (x : (P c).X) (u : (P c).U x),
    step (c, g.val, x.val, u.val) = ((P c).step g x u).val
  losing_eq : ∀ c (t : (P c).T) (a b : Fin A),
    losing (c, t.val, a.val, b.val) = decide ((a,b) ∈ (P c).game.losing t)

structure SiteAccess (P : Code → PortData A d κ) where
  index : ∀ c, (P c).Sites ≃ Fin (Fintype.card (P c).Sites)
  size_comp : Computable (fun c => Fintype.card (P c).Sites)
  decode : Code × ℕ → ℕ × ℕ × ℕ
  decode_comp : Computable decode
  decode_eq : ∀ c (i : (P c).Sites), decode (c, (index c i).val) =
    (i.1.1.val, i.1.2.val, i.2.val)

variable {P : Code → PortData A d κ}

structure EdgeAccess (e : SiteAccess P) where
  moved : Code × ℕ → ℕ
  count : Code × Bool × ℕ × ℕ → ℕ
  moved_comp : Computable moved
  count_comp : Computable count
  moved_eq : ∀ c (i : (P c).Sites), moved (c, (e.index c i).val) =
    LossExpansion.movingCount (P c).step i
  count_eq : ∀ c (b : Bool) (i j : (P c).Sites),
    count (c, b, (e.index c i).val, (e.index c j).val) =
      (Finset.univ.filter fun k : (P c).Edges =>
        (P c).sign k = b ∧ (P c).row k = i ∧ (P c).col k = j).card

structure WalshAccess (e : SiteAccess P) (r : Code → ℕ) where
  signs : ∀ c, RegisterSigns (P c).Sites (r c)
  bit : Code × ℕ × ℕ → Bool
  bit_comp : Computable bit
  bit_eq : ∀ c (i : (P c).Sites) (a : Fin (r c)),
    bit (c, (e.index c i).val, a.val) = decide ((signs c).w i a = 1)

structure MatchAccess (e : SiteAccess P) where
  matching : ∀ c, (P c).Matchings
  adj : Code × Bool × ℕ × ℕ × ℕ → Bool
  adj_comp : Computable adj
  adj_eq : ∀ c (t : GameColors A d) (i j : (P c).Sites),
    adj (c, t.1, t.2.val, (e.index c i).val, (e.index c j).val) =
      decide ((matching c).f t i = some j)

end Capacity
