import Networks.FullRelayModel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Finite cuts of the single-source, silent-destination network. -/

namespace Networks.CutIndex

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The source is always on the transmitting side of the cut. Its column is `none`. -/
abbrev Input (S : Finset ι) := Option {i // i ∈ S}

/-- The destination is always outside the cut. Its row is `none`. -/
abbrev Output (S : Finset ι) := Option {i // i ∉ S}

/-- The complete set of network cuts is represented by the finite set of relay subsets. -/
def cuts (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (Finset ι) :=
  Finset.univ.powerset

@[simp] theorem mem_cuts (S : Finset ι) : S ∈ cuts ι := by
  simp [cuts]

/-- The node count includes both terminals. -/
def nodeCount (ι : Type) [Fintype ι] : ℕ := Fintype.card ι + 2

/-- The number of rows and columns of every crossing matrix sums to the node count. -/
theorem card_input_add_output (S : Finset ι) :
    Fintype.card (Input S) + Fintype.card (Output S) = nodeCount ι := by
  have h := Fintype.card_le_of_injective (fun i : {i // i ∈ S} => i.val) Subtype.val_injective
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_subtype_compl]
  unfold nodeCount
  omega

/-- The gain bound includes the optional direct source-to-destination link. -/
def gainBound (H : RelayChannel ι) (direct : ℚ) (G : ℕ) : Prop :=
  |direct| ≤ (G : ℚ) ∧ (∀ i, |H.source i| ≤ (G : ℚ)) ∧
    (∀ i, |H.sink i| ≤ (G : ℚ)) ∧ ∀ i j, |H.gain i j| ≤ (G : ℚ)

/-- Each row is a receiving node outside the cut. Each column is a transmitting
node in the cut. -/
def crossing (H : RelayChannel ι) (direct : ℚ) (S : Finset ι) :
    Matrix (Output S) (Input S) ℚ
  | none, none => direct
  | some i, none => H.source i.val
  | none, some j => H.sink j.val
  | some i, some j => H.gain i.val j.val

/-- Real matrix of gains in the channel formula. -/
def realCrossing (H : RelayChannel ι) (direct : ℚ) (S : Finset ι) :
    Matrix (Output S) (Input S) ℝ :=
  (crossing H direct S).map Rat.cast

/-- Reindexing a covariance objective does not change the determinant. -/
theorem det_push_submatrix {a b a' b' : Type} [Fintype a] [Fintype b]
    [Fintype a'] [Fintype b'] [DecidableEq a] [DecidableEq b]
    [DecidableEq a'] [DecidableEq b']
    (B : Matrix b a ℝ) (K : Matrix a a ℝ) (e : a' ≃ a) (f : b' ≃ b) :
    (1 + B.submatrix f e * K.submatrix e e * (B.submatrix f e)ᵀ).det =
      (1 + B * K * Bᵀ).det := by
  change (1 + B.submatrix f e * K.submatrix e e * Bᵀ.submatrix e f).det = _
  rw [submatrix_mul_equiv, submatrix_mul_equiv, ← submatrix_one_equiv f]
  exact det_submatrix_equiv_self f (1 + B * K * Bᵀ)

/-- Reindexing the independent-input covariance objective. -/
theorem det_gram_submatrix {a b a' b' : Type} [Fintype a] [Fintype b]
    [Fintype a'] [Fintype b'] [DecidableEq b] [DecidableEq b']
    (B : Matrix b a ℝ) (e : a' ≃ a) (f : b' ≃ b) :
    (1 + B.submatrix f e * (B.submatrix f e)ᵀ).det = (1 + B * Bᵀ).det := by
  change (1 + B.submatrix f e * Bᵀ.submatrix e f).det = _
  rw [submatrix_mul_equiv, ← submatrix_one_equiv f]
  exact det_submatrix_equiv_self f (1 + B * Bᵀ)

end Networks.CutIndex

namespace Networks.FullRelayChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Count the relays and both terminals. -/
def nodeCount (_ : FullRelayChannel ι) : ℕ := CutIndex.nodeCount ι

/-- Every gain, including the direct gain, lies between `-G` and `G`. -/
def gainBound (H : FullRelayChannel ι) (G : ℕ) : Prop :=
  CutIndex.gainBound H.toRelayChannel H.direct G

/-- The rational crossing matrix of the full network. -/
abbrev crossing (H : FullRelayChannel ι) (S : Finset ι) :=
  CutIndex.crossing H.toRelayChannel H.direct S

/-- The real crossing matrix of the full network. -/
abbrev realCrossing (H : FullRelayChannel ι) (S : Finset ι) :=
  CutIndex.realCrossing H.toRelayChannel H.direct S

end Networks.FullRelayChannel
