import Capacity.EncodeBlocks
import Capacity.Main

/-! The projection-game input in the site coordinates of the block construction. -/

namespace Capacity
open Nat.Partrec (Code)

/-- One family with a fixed even site count, gap, and coefficient alphabets. -/
structure SiteInput (l : ℕ) where
  dim : 0 < l
  parity : Even l
  m : Code → ℕ
  positive : ∀ c, 0 < m c
  mComputable : Computable m
  coupling : ∀ c, EncodeBlocks.Couplings l (m c)
  field : ∀ c, EncodeBlocks.Fields l (m c)
  threshold : Code → ℚ
  Δ : ℚ
  gap : 0 < Δ
  bVals : Finset ℚ
  rVals : Finset ℚ
  partialPermutation : ∀ c i j, i < j → EncodeBlocks.PartialPermutation (coupling c i j)
  nonpos : ∀ c i j, i < j → ∀ x y, coupling c i j x y ≤ 0
  bEntries : ∀ c i j, i < j → ∀ x y, coupling c i j x y ∈ bVals
  rEntries : ∀ c i x, field c i x ∈ rVals
  yes : ∀ c, (c.eval 0).Dom → ∃ k : ℕ, 0 < k ∧
    let g := EncodeBlocks.data (positive c) (coupling c) (field c) (threshold c)
    ∃ Q : Fin l → g.SiteMatrix k, (∀ i, Edge.IsProjection (Q i)) ∧
      (∑ i, (Q i).trace) = ((l * m c : ℕ) : ℝ) * k / 2 ∧
      (threshold c : ℝ) ≤ g.siteScore k Q
  no : ∀ c, ¬ (c.eval 0).Dom → ∀ k : ℕ, 0 < k →
    let g := EncodeBlocks.data (positive c) (coupling c) (field c) (threshold c)
    ∀ Q : Fin l → g.SiteMatrix k, (∀ i, Edge.IsProjection (Q i)) →
      g.siteScore k Q ≤ (threshold c : ℝ) - Δ

namespace SiteInput
variable {l : ℕ} (h : SiteInput l)

abbrev data (c : Code) : Data l :=
  EncodeBlocks.data (h.positive c) (h.coupling c) (h.field c) (h.threshold c)

theorem game (c : Code) : (h.data c).Game c h.Δ :=
  (h.data c).game_of_siteScore
    (EncodeBlocks.data_A (h.positive c) (h.coupling c) (h.field c) (h.threshold c))
    (EncodeBlocks.skew (h.positive c) (h.coupling c) (h.field c) (h.threshold c))
    (EncodeBlocks.zero_site (h.positive c) (h.coupling c) (h.field c) (h.threshold c))
    (h.yes c) (h.no c)

theorem sparseGames
    (offset : ∃ a : Code → QCode, Computable a ∧ ∀ c, (a c).val = (h.data c).offset)
    (encoding : ∀ s : ℚ, 0 < s → s ≤ 1 →
      Computable (fun c => ((h.data c).H s (Promise.xi l)).encode)) :
    SparseGames l h.data h.Δ (EncodeBlocks.levels h.dim)
      (EncodeBlocks.bAlphabet l h.bVals) (insert 0 h.rVals) l := by
  refine ⟨h.dim, h.parity, h.gap, h.game, ?_, ?_, ?_, ?_, offset, encoding⟩
  · intro c
    exact EncodeBlocks.construction (h.positive c) (h.coupling c) (h.field c) (h.threshold c)
      h.dim h.bVals h.rVals (h.partialPermutation c) (h.nonpos c) (h.bEntries c) (h.rEntries c)
  · intro c
    exact EncodeBlocks.comm (h.positive c) (h.coupling c) (h.field c) (h.threshold c)
  · intro c
    exact EncodeBlocks.skew (h.positive c) (h.coupling c) (h.field c) (h.threshold c)
  · intro c
    exact EncodeBlocks.distinct (h.positive c) (h.coupling c) (h.field c) (h.threshold c) h.dim

theorem sparseGameInput
    (offset : ∃ a : Code → QCode, Computable a ∧ ∀ c, (a c).val = (h.data c).offset)
    (encoding : ∀ s : ℚ, 0 < s → s ≤ 1 →
      Computable (fun c => ((h.data c).H s (Promise.xi l)).encode)) : SparseGameInput :=
  ⟨l, h.data, h.Δ, _, _, _, _, h.sparseGames offset encoding⟩

end SiteInput
end Capacity
