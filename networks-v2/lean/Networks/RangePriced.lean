import Networks.RangeTransfer

/-! Interface to the fixed, priced scalar core. The operating point may
change with the target. Its support, anchor count and user count stay fixed. -/

noncomputable section
namespace Networks.Range

variable {k : ℕ}

def Contact.Active (c : Contact) (r T ρ w : ℝ) : Prop :=
  0 < c.b ∧ 0 < c.d ∧ |c.b^2 / w - T| < ρ ∧ |r * c.d^2 / (1 - w) - T| < ρ

/-- The selected height affects only this last rank. -/
def topRank (L : ℕ) (q : GridIndex) : ℝ :=
  (gridSegmentPoint q (programTop q)).2 / (3 * L)

def oldRate (L n : ℕ) (r : ℝ) (o : Contact) : ℝ :=
  n * o.rate r (1 / L)

def gridSum (L n : ℕ) (r : ℝ) (o : Contact) (q : GridIndex)
    (x : Fin 8 → Contact) (y : Contact) : ℝ :=
  oldRate L n r o + L * ((∑ i, (x i).rate r (Contact.horizontalRank L q i)) +
    y.rate r (topRank L q))

/-- The supporting inequality is in the unscaled coordinates of the
program body. Readout ranks are divided by 3L. -/
def PricedAt (H₀ : ScalarIC (Fin k)) (L n : ℕ) (r T ρ K η : ℝ) : Prop :=
  ∀ o : Contact, o.Active r T ρ (1 / L) → 0 < o.price r (1 / L) →
    o.price r (1 / L) < η →
    ∃ θ : ℝ, 0 < θ ∧ ∀ (q : GridIndex) (x : Fin 8 → Contact) (y : Contact),
      (∀ i, (x i).Active r T ρ (Contact.horizontalRank L q i)) →
      y.Active r T ρ (topRank L q) →
      let p := fun i => (x i).price r (Contact.horizontalRank L q i)
      let s := y.price r (topRank L q)
      0 < s → (∀ i, 0 < p i) → (∑ i, p i) + s < θ →
      (∀ b ∈ programBody, gridFunctional (fun i => p i / s) b ≤
        gridFunctional (fun i => p i / s) (gridSegmentPoint q (programTop q))) →
      CoreAt H₀ T K (gridSum L n r o q x y)

/-- The window and the dependence penalty can depend on T. -/
def PricedGrid (H₀ : ScalarIC (Fin k)) : Prop :=
  ∃ L n : ℕ, 2 ≤ L ∧ k = 2 * (n + 9 * L) ∧
  ∀ δ : ℝ, 0 < δ → ∃ (T r ρ : ℚ) (K η : ℝ),
    0 < (T : ℝ) ∧ (T : ℝ) < δ ∧ 0 < (r : ℝ) ∧ 0 < (ρ : ℝ) ∧
    0 ≤ K ∧ 0 < η ∧ PricedAt H₀ L n r T ρ K η

end Networks.Range

