import Networks.CutEstimate

/-! Zero padding puts the crossing matrix of every cut on the same index type. -/

namespace Networks.CutEffective

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The row and column indexed by `none` represent the destination and source,
respectively. The remaining rows or columns outside the crossing matrix are zero. -/
noncomputable def maskedCrossing (H : FullRelayChannel ι) (S : Finset ι) :
    Matrix (Option ι) (Option ι) ℝ
  | none, none => H.direct
  | some i, none => if i ∉ S then ↑(H.source i) else 0
  | none, some j => if j ∈ S then ↑(H.sink j) else 0
  | some i, some j => if i ∉ S ∧ j ∈ S then ↑(H.gain i j) else 0

/-- Put the terminal in the first block along with the active relays. -/
private def optionSplit (p : ι → Prop) [DecidablePred p] :
    Option {i // p i} ⊕ {i // ¬p i} ≃ Option ι where
  toFun
    | .inl none => none
    | .inl (some i) => some i.val
    | .inr i => some i.val
  invFun
    | none => .inl none
    | some i => if h : p i then .inl (some ⟨i, h⟩) else .inr ⟨i, h⟩
  left_inv := by
    rintro ((_|⟨i, hi⟩)|⟨i, hi⟩) <;> simp [*]
  right_inv := by
    rintro (_|i)
    · rfl
    · by_cases hi : p i <;> simp [hi]

private theorem maskedCrossing_blocks (H : FullRelayChannel ι) (S : Finset ι) :
    (maskedCrossing H S).submatrix (optionSplit (· ∉ S)) (optionSplit (· ∈ S)) =
      fromBlocks (H.realCrossing S) 0 0 0 := by
  ext i j
  rcases i with (_ | ⟨i, hi⟩) | ⟨i, hi⟩ <;>
    rcases j with (_ | ⟨j, hj⟩) | ⟨j, hj⟩ <;>
    simp [optionSplit, maskedCrossing, CutIndex.realCrossing, CutIndex.crossing, *]

/-- The unused output coordinates contribute an identity block to the covariance. -/
theorem maskedCrossing_det (H : FullRelayChannel ι) (S : Finset ι) :
    (1 + maskedCrossing H S * (maskedCrossing H S)ᵀ).det = (H.cutDet S : ℝ) := by
  rw [H.cast_cutDet, ← CutIndex.det_gram_submatrix (maskedCrossing H S)
    (optionSplit (· ∈ S)) (optionSplit (· ∉ S)), maskedCrossing_blocks]
  rw [fromBlocks_transpose, transpose_zero, transpose_zero, transpose_zero,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [← fromBlocks_one, fromBlocks_add]
  simp

end Networks.CutEffective
