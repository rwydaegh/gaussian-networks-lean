import Networks.ICSumTable
import Networks.Degree

/-! The computable finite tests used to enumerate interference sum rates. -/

noncomputable section

namespace Networks.ICSum

open Letters Letters.Channel Letters.Operational MeasureTheory Capacity

variable {ι : Type} [Fintype ι] (H : ScalarIC ι)

/-- The integer field `n` is one less than the positive block length.
The integer `m` counts all joint messages. Both tests concern unit powers.
The factor in `dense` allows the search to use a union bound over receivers. -/
structure Certificate (α : Type) [Primcodable α] where
  valid : α → Bool
  m : α → ℕ
  n : α → ℕ
  t : α → QCode
  valid_comp : Computable valid
  m_comp : Computable m
  n_comp : Computable n
  t_comp : Computable t
  sound : ∀ a, valid a = true →
    ∃ (d : ℕ) (u : ι → User d),
      m a = ∏ i, Fintype.card (u i).M ∧ n a + 1 = d ∧
      0 < ((t a).val : ℝ) ∧ ((t a).val : ℝ) < 1 / 2 ∧
      H.jointError u < ((t a).val : ℝ) ∧
      ∀ i, (∫ m, ‖(u i).X m‖ ^ 2 ∂Fano.uniform (u i).M) < d
  dense : ∀ (d : ℕ), 0 < d → ∀ u : ι → User d, (∀ i, IsTable (u i)) →
    (∀ i, (∫ m, ‖(u i).X m‖ ^ 2 ∂Fano.uniform (u i).M) < d) →
    ∀ T : ℝ, 0 < T → T < 1 / 2 → (Fintype.card ι : ℝ) * H.jointError u < T →
      ∃ a, valid a = true ∧ m a = ∏ i, Fintype.card (u i).M ∧ n a + 1 = d ∧
        ((t a).val : ℝ) ≤ T

def Effective : Prop := ∃ (α : Type) (_ : Primcodable α), Nonempty (Certificate H α)

end Networks.ICSum
