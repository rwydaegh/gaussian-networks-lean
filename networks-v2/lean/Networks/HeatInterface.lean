import Networks.LupinDraftChannel
import Networks.Expansion

/-! The finite-law entropy comparison with the physical gains of the
small-signal construction. All rates are in ordinary nats. The edge loss
and each term in `reward` use the doubled convention. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin Expansion.Projection MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] [DecidableEq V]

def incoming (E : Finset (V × V)) (i : V) : Finset V :=
  Finset.univ.filter fun j => (j,i) ∈ E

def outgoing (E : Finset (V × V)) (i : V) : Finset V :=
  Finset.univ.filter fun j => (i,j) ∈ E

@[simp] theorem mem_incoming {E : Finset (V × V)} {i j : V} :
    j ∈ incoming E i ↔ (j,i) ∈ E := by simp [incoming]

@[simp] theorem mem_outgoing {E : Finset (V × V)} {i j : V} :
    j ∈ outgoing E i ↔ (i,j) ∈ E := by simp [outgoing]

structure Bounded (Δ : ℕ) (E : Finset (V × V)) : Prop where
  loopless : ∀ i, (i,i) ∉ E
  indegree : ∀ i, (incoming E i).card ≤ Δ
  outdegree : ∀ i, (outgoing E i).card ≤ Δ

def neighborhood (E : Finset (V × V)) (i : V) : Finset V :=
  insert i (incoming E i)

def senders (E : Finset (V × V)) (i : V) : Finset (V × Bool) :=
  neighborhood E i ×ˢ Finset.univ

omit [DecidableEq V] in
def reward {n : ℕ} (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (x : V → ℝ) (κ : ℝ) (P : V → Assignment (Fin n)) : ℝ :=
  (∑ i, draftPair l (p i) (x i) (rank (P i))) - κ * Expansion.loss E overlap P

def FiniteComparison (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (x : V → ℝ) (κ K : ℝ) : Prop :=
  let H := draftChannel (incoming E) l p
  ∀ {n : ℕ}, 0 < n → ∀ (ν : Measure (V × Bool → Letters.Channel.Space n))
    [IsProbabilityMeasure ν],
    (∃ s : Set (V × Bool → Letters.Channel.Space n), s.Finite ∧ ∀ᵐ w ∂ν, w ∈ s) →
    H.average ν (fun _ => id) → ScalarIC.totalCorrelation ν ≠ ∞ →
    ∃ P : V → Assignment (Fin n),
      (∑ i, H.score ν i) ≤ (n : ℝ) * (reward E l p x κ P / 2) +
        K * (ScalarIC.totalCorrelation ν).toReal

/-- The constants are chosen before the graph and the individual powers. -/
def Window (Δ : ℕ) (l : Links) (T κ K : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (E : Finset (V × V)), Bounded Δ E →
    ∀ (p : V → DraftPower) (x : V → ℝ), (∀ i, 0 < x i) → (∀ i, x i < 1) →
    (∀ i, DraftPriceWindow l (p i) (x i) T) → FiniteComparison E l p x κ K

/-- The degree bound fixes the gain window. All admissible contact
levels may be used, with constants uniform over the laws and graphs. -/
def Comparison : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ → ∃ ε : ℝ, 0 < ε ∧
    ∀ l : Links, DraftLinkWindow l → physicalXi l ≤ ε ^ 2 → physicalT l ≤ ε ^ 4 →
    ∀ T : ℝ, 0 < T → T ≤ 1 / 100 →
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ Window Δ l T κ K

end Networks.Heat
