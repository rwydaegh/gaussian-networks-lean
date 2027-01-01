import Networks.PriceLowerProjection
import Networks.PriceLowerRobust
import Networks.PriceCore

/-! Operational coding from sequences of projections with vanishing
normalized overlaps. No finite witness has to be exactly orthogonal. -/

noncomputable section

namespace Networks.Price

open Lupin

variable {V κ : Type} [Fintype V] [DecidableEq V] [Fintype κ]

/-- Every sender attains its target in the same operational region. -/
theorem achievable_approx {E : Finset (V × V)} {x : V → ℝ}
    (e : (V × Bool) ≃ κ) (l : CoreScore.Links) (p : V → DraftPower)
    (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) (ha : ApproxApproaches E x) :
    (target l p x ∘ e.symm) ∈ (reindex e (draftChannel (Heat.incoming E) l p)).region :=
  achievable_of_robust robustCoding e l p hx hx1 ha

/-- This discharges the coding input to the physical price construction. -/
theorem projectedCoding : ProjectedCoding := by
  intro V _ _ k E x e l p hx hx1 ha
  exact achievable_approx e l p hx hx1 ha

end Networks.Price
