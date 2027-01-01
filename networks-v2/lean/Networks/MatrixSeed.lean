import Networks.MatrixPrintWords

/-! Integer polynomial seed lists. Words are stored rightmost letter first. -/
noncomputable section
namespace Networks.MatrixSeed
open Networks.MatrixClock Networks.MatrixPrintWords
open scoped Matrix Matrix.Norms.Frobenius

structure ListOfRows (m : ℕ) where
  L : ℕ
  slots : m ≤ L
  pos : 0 < L
  rows : List (List (Bool × List (Fin L)))

namespace ListOfRows
variable {m N : ℕ} (s : ListOfRows m)
def loss (x : Fin m → Bool) (Z : Fin s.L → Mat N) : ℝ :=
  (s.rows.map fun row => ‖eval Z row‖^2).sum +
    ∑ i, ‖Z (Fin.castLE s.slots i) - (if x i then 1 else 0)‖^2

def Gap (x : Fin m → Bool) (P : ℝ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ Z : Fin s.L → Mat N, (∀ i, Capacity.Edge.IsProjection (Z i)) →
    (N : ℝ) ≤ P^2 * s.loss x Z

def Perfect (x : Fin m → Bool) : Prop :=
  ∃ (N : ℕ) (_hn : 0 < N) (Z : Fin s.L → Mat N), (∀ i, Capacity.Edge.IsProjection (Z i)) ∧
    (∀ row ∈ s.rows, eval Z row = 0) ∧ ∀ i, Z (Fin.castLE s.slots i) = if x i then 1 else 0

def size : ℕ := s.L + s.rows.length +
  (s.rows.map fun row => row.length + letters row).sum

end ListOfRows
end Networks.MatrixSeed
