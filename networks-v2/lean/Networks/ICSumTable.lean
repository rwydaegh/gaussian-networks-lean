import Networks.CoreModel

/-! Rational finite tables for scalar interference channels. -/

noncomputable section
namespace Networks.ICSum

open Letters.Channel Letters.Operational

/-- A finite Boolean decision table on rational half-open boxes. -/
def IsTable {n : ℕ} (u : User n) : Prop :=
  (∀ m t, ∃ q : ℚ, u.X m t = (q : ℝ)) ∧
  ∃ (l : List (Fin n × ℚ)) (f : List Bool → u.M), ∀ x, u.decode x =
    f (l.map fun p => decide (x p.1 < (p.2 : ℝ)))

end Networks.ICSum
