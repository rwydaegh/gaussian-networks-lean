import Networks.LupinDraftChannel
import Networks.Expansion

/-! Individual rates and finite orthogonal approximations for a prescribed
vector of ranks. Rates use ordinary nats. The rank prices use doubled nats. -/

noncomputable section

namespace Networks.Price

open CoreScore Lupin Expansion.Projection

variable {V : Type}

def rate (l : Links) (p : DraftPower) (x : ℝ) : Bool → ℝ
  | false => x * Real.log (1 + draftFirstSNR p x) / 2
  | true => (1 - x) * Real.log (1 + draftSecondSNR l p x) / 2

def target (l : Links) (p : V → DraftPower) (x : V → ℝ) (i : V × Bool) : ℝ :=
  rate l (p i.1) (x i.1) i.2

def slope (l : Links) (p : DraftPower) (x : ℝ) : ℝ :=
  phi (draftFirstSNR p x) - phi (draftSecondSNR l p x)

def Approaches (E : Finset (V × V)) (x : V → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∃ P : V → Assignment (Fin d),
    (∀ v, |rank (P v) - x v| < ε) ∧ (∀ e ∈ E, overlap (P e.1) (P e.2) = 0)

end Networks.Price
