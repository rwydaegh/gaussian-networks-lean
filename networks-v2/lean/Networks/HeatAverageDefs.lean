import Networks.HeatInterface

/-! Physical prices and the doubled priced comparison for one finite posterior. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin Expansion.Projection MeasureTheory Letters.Channel

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
def physicalPrice (l : Links) (p : V → DraftPower) (x : V → ℝ) (i : V × Bool) : ℝ :=
  if i.2 then draftPriceB l (p i.1) (x i.1) else draftPriceA l (p i.1) (x i.1)

omit [DecidableEq V] in
def contactReward {n : ℕ} (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (x : V → ℝ) (κ : ℝ) (P : V → Assignment (Fin n)) : ℝ :=
  (∑ i, (rank (P i) * phi (draftFirstSNR (p i) (x i)) +
    (1 - rank (P i)) * phi (draftSecondSNR l (p i) (x i)))) -
      κ * Expansion.loss E overlap P

def ClassPricedComparison (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (x : V → ℝ) (κ K : ℝ) {n : ℕ} (Q : Measure (V × Bool → Space n)) : Prop :=
  ∃ P : V → Assignment (Fin n),
    2 * (∑ i, draftPhysicalScore (incoming E) l p Q i) -
      (∑ i, physicalPrice l p x i * ∫ z, ‖draftWords l p z i‖ ^ 2 ∂Q) ≤
      (n : ℝ) * contactReward E l p x κ P + K * (ScalarIC.totalCorrelation Q).toReal

end Networks.Heat
