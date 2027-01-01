import Capacity.Edges
import Mathlib.Analysis.Matrix.Normed

/-! Signed triple tests on real orthogonal projections. -/

namespace Networks.SeedSigns

open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

/-- The three variable indices and a bit that selects the negative sign. -/
abbrev Triple := ℕ × ℕ × ℕ × Bool

def reflection {N : ℕ} (P : Mat N) : Mat N := 1 - (2 : ℝ) • P

/-- The signed product error and the three pairwise commutators in slot order. -/
def defects {N : ℕ} (P : ℕ → Mat N) (row : Triple) : Fin 4 → Mat N :=
  let (i, j, k, b) := row
  let A := reflection (P i)
  let B := reflection (P j)
  let C := reflection (P k)
  ![A * B - (if b then -C else C), A * B - B * A,
    A * C - C * A, B * C - C * B]

/-- Exact realization on the positive branch and one large residual on a listed row
on the negative branch. The squared Frobenius norm is unnormalized. -/
structure Promise (rows : List Triple) (gap : ℝ) (ok : Prop) : Prop where
  complete : ok → ∃ N, 0 < N ∧ ∃ P : ℕ → Mat N,
    (∀ i, Capacity.Edge.IsProjection (P i)) ∧ ∀ row ∈ rows, ∀ t, defects P row t = 0
  sound : ¬ ok → ∀ N, 0 < N → ∀ P : ℕ → Mat N,
    (∀ i, Capacity.Edge.IsProjection (P i)) →
    ∃ row ∈ rows, ∃ t, gap * (N : ℝ) / 4 ≤ ‖defects P row t‖ ^ 2

end

end Networks.SeedSigns
