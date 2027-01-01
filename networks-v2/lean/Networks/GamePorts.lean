import Networks.GameLoss

/-! The occurrence graph of a finite measured game. Each port carries one
question. The transfer to an unweighted graph removes self comparisons and
treats parallel restrictions as one forbidden set. -/

noncomputable section
namespace Networks.GamePorts
open Capacity GameLoss
open scoped Classical
variable {d : ℕ} {κ : ℝ} (P : PortData 16 d κ)

def IsLeft (p : Point P) : Prop := ∃ t, P.game.port (t, false) = p

def RawAdj (p q : Point P) : Prop :=
  p ≠ q ∧ ((∃ t, P.game.port (t, false) = p ∧ P.game.port (t, true) = q) ∨
    ∃ g, GameLoss.move P g p = q)

def RawBad (p q : Point P) (a b : Fin 16) : Prop :=
  (∃ t, P.game.port (t, false) = p ∧ P.game.port (t, true) = q ∧ (a,b) ∈ P.game.losing t) ∨
  ((∃ g, GameLoss.move P g p = q) ∧ a ≠ b)

def hue (p : Point P) (a : Fin 16) : Fin 32 :=
  if IsLeft P p then ⟨a.val, by omega⟩ else ⟨16 + a.val, by omega⟩

theorem hue_injective (p : Point P) : Function.Injective (hue P p) := by
  intro a b h
  have he := congrArg Fin.val h
  unfold hue at he
  split at he <;> simp only at he <;> omega

theorem hue_distinct {p q : Point P} {a b : Fin 16} (h : RawBad P p q a b) :
    hue P p a ≠ hue P q b := by
  intro heq
  have he := congrArg Fin.val heq
  rcases h with ⟨t, rfl, rfl, _⟩ | ⟨_, hne⟩
  · have hleft : IsLeft P (P.game.port (t, false)) := ⟨t, rfl⟩
    have hright : ¬ IsLeft P (P.game.port (t, true)) := by
      rintro ⟨u, hu⟩
      cases congrArg Prod.snd (P.game.port_injective hu)
    simp only [hue, ite_eq_left hleft, ite_eq_right hright] at he
    omega
  · unfold hue at he
    split at he <;> split at he <;> simp only at he <;> omega

end Networks.GamePorts
