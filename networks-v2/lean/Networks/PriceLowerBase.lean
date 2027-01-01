import Networks.PriceBase
import Networks.CoreLower

/-!
Scalar codes that tolerate bounded shifts. Their inner block length is
chosen before the dimensions of the approximating projections. The
direction maps use the same inner block length at every receiver.
-/

noncomputable section

namespace Networks.Price

open Expansion.Projection Filter Letters.Channel Letters.Operational
  MeasureTheory ProbabilityTheory

variable {V : Type}

/-- Ranks approach their targets while the normalized edge overlaps vanish. -/
def ApproxApproaches (E : Finset (V × V)) (x : V → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∃ P : V → Assignment (Fin d),
    (∀ v, |rank (P v) - x v| < ε) ∧ (∀ e ∈ E, overlap (P e.1) (P e.2) < ε)

theorem Approaches.approx {E : Finset (V × V)} {x : V → ℝ} (ha : Approaches E x) :
    ApproxApproaches E x := by
  intro ε hε
  obtain ⟨d,hd,P,hr,hz⟩ := ha ε hε
  exact ⟨d,hd,P,hr,fun e he => (hz e he).trans_lt hε⟩

/-- A fixed code on the active dimensions. The energy and log-cardinality
are measured per physical use, including inactive dimensions. -/
structure RobustCode (g x ε δ : ℝ) (d r B : ℕ) where
  user : User (r * B)
  power : ∀ m, ‖user.X m‖ ^ 2 ≤ ((d * B : ℕ) : ℝ)
  rate : CoreScore.isolatedRate g x - ε ≤ Real.log (Fintype.card user.M) / (d * B : ℕ)
  error : ∀ m (w : Space (r * B)), ‖w‖ ^ 2 ≤ δ * (d * B : ℕ) →
    (stdGaussian (Space (r * B))).real
      {z | user.decode (g • user.X m + (w + z)) ≠ m} ≤ ε

/-- The robustness threshold is allowed to depend on B. It is chosen
before the rank witness and therefore must be uniform in r and d. -/
def RobustCoding : Prop :=
  ∀ g x ε : ℝ, 0 < g → 0 < x → 0 < ε → ∀ᶠ B : ℕ in atTop,
    ∃ δ : ℝ, 0 < δ ∧ ∀ d r : ℕ, 0 < d → |(r : ℝ) / d - x| < δ →
      Nonempty (RobustCode g x ε δ d r B)

/-- A family of coordinate systems for transmission and projection.
The receiver map is a left inverse and preserves standard white noise. -/
structure Coordinates (d B r : ℕ) where
  enc : Space (r * B) →ₗᵢ[ℝ] Space (d * B)
  dec : Space (d * B) →ₗ[ℝ] Space (r * B)
  left : ∀ x, dec (enc x) = x
  noise : MeasurePreserving dec (stdGaussian _) (stdGaussian _)

/-- Tiny normalized overlaps suffice after discarding a small fraction
of each sender's dimensions with the largest projected leakage. -/
def SmallDirections : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : ι → ι → Prop) (x : ι → ℝ),
    (∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∃ P : ι → Assignment (Fin d),
      (∀ i, |rank (P i) - x i| < ε) ∧
      (∀ i j, A i j → overlap (P i) (P j) < ε)) →
    ∀ B : ℕ, 0 < B → ∀ δ : ℝ, 0 < δ →
      ∃ d : ℕ, 0 < d ∧ ∃ r : ι → ℕ, ∃ C : ∀ i, Coordinates d B (r i),
        (∀ i, |(r i : ℝ) / d - x i| < δ) ∧
        ∀ i j, A i j → ∀ u, ‖(C i).dec ((C j).enc u)‖ ≤ δ * ‖u‖

/-- Uniformly small operator leakage after restriction to subspaces. -/
def Trim : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : ι → ι → Prop) (x : ι → ℝ),
    (∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∃ P : ι → Assignment (Fin d),
      (∀ i, |rank (P i) - x i| < ε) ∧
      (∀ i j, A i j → overlap (P i) (P j) < ε)) →
    ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, 0 < d ∧ ∃ Q : ι → Assignment (Fin d),
      (∀ i, |rank (Q i) - x i| < δ) ∧
      ∀ i j, A i j → ∀ u : Space d,
        ‖(Q i).val.toEuclideanLin ((Q j).val.toEuclideanLin u)‖ ≤ δ * ‖u‖

end Networks.Price
