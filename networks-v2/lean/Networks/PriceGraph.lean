import Networks.PriceLowerBase
import Networks.PricePressure

/-! The two projection estimates needed from packing at a supported point.
The body coordinates have their original normalization. A readout coordinate
is divided by three for the affine test and by L for each copy. -/

noncomputable section

namespace Networks.Price

open Expansion Expansion.Projection

abbrev Vertex (J : Type) (L : ℕ) (R : Type) := (J × Fin L) ⊕ (Fin L × R)

variable {J R : Type} {L : ℕ}

def ranks (J : Type) (L : ℕ) (x : R → ℝ) : Vertex J L R → ℝ :=
  Sum.elim (fun _ => 1 / (L : ℝ)) (fun w => x w.2 / (3 * L))

variable [Fintype J] [Fintype R]

def Supported (E : Finset (Edge (Vertex J L R))) (K : ℝ) (B : Set (R → ℝ))
    (x : R → ℝ) : Prop :=
  ApproxApproaches E (ranks J L x) ∧
  ∀ s : R → ℝ, (∀ j, 0 < s j) →
    (∀ b ∈ B, (∑ j, s j * b j) ≤ (∑ j, s j * x j)) →
    ∀ n : ℕ, 0 < n → ∀ P : Vertex J L R → Assignment (Fin n),
      (∑ j, s j * ((∑ ℓ, rank (P (.inr (ℓ,j)))) - x j / 3)) ≤
        (∑ j, s j) * K * residual id E P

/-- All assignments are tested, including unequal ranks at different
copies of a readout. The factor three is independent of the graph size. -/
theorem Supported.bound {E : Finset (Edge (Vertex J L R))} {K η κ : ℝ}
    {B : Set (R → ℝ)} {x : R → ℝ} (h : Supported E K B x)
    (hL : 0 < L) (hE : ∀ j, cliqueEdges id (Fin L × R) j ⊆ E)
    {s : R → ℝ} (hs : ∀ j, 0 < s j)
    (hsup : ∀ b ∈ B, (∑ j, s j * b j) ≤ (∑ j, s j * x j))
    (hη : 0 ≤ η) (hpay : (∑ j, s j) * K ≤ η) (hprice : 3 * η ≤ κ)
    {n : ℕ} (hn : 0 < n) (P : Vertex J L R → Assignment (Fin n)) :
    (∑ v, Sum.elim (fun _ => η) (fun w : Fin L × R => s w.2) v *
      (rank (P v) - ranks J L x v)) - κ * loss E overlap P ≤ 0 :=
  pressure_three hL hn E hE P x s (h.2 s hs hsup n hn P) hη hpay hprice

/-- One oriented graph realizes the whole body. Neither the edge set nor
the recovery constant can depend on the target point. -/
def PackedBody (B : Set (R → ℝ)) : Prop :=
  ∃ J : Type, ∃ _ : Fintype J, ∃ L : ℕ, 2 ≤ L ∧
    ∃ E : Finset (Edge (Vertex J L R)),
      (∀ v, (v,v) ∉ E) ∧ (∀ j, cliqueEdges id (Fin L × R) j ⊆ E) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ B, Supported E K B x

end Networks.Price
