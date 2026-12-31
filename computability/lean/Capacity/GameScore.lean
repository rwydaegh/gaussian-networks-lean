import Capacity.GameGeometry
import Capacity.Matching
import Capacity.RegisterScore
import Capacity.RoundBlocks

/-! The matching, repeated register, and positive-contraction rounding
steps of the game reduction, with arbitrary finite vertex and edge sets. -/

noncomputable section
namespace Capacity

/-- Two sets of colors, one for each sign. -/
abbrev Colors (D : ℕ) := Bool × Fin (2 * D)

/-- The partial permutations of an edge coloring reproduce the signed
product sum, including repeated edges. -/
structure SignedMatching {I E : Type} [Fintype I] [Fintype E]
    (D : ℕ) (row col : E → I) (sign : E → Bool) where
  f : Colors D → I ≃. I
  sum : ∀ F : I → I → ℝ,
      (∑ j, Ties.sign j.1 * (∑ i, (f j i).casesOn 0 fun k => F i k)) =
        ∑ e, Ties.sign (sign e) * F (row e) (col e)

namespace SignedMatching

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
variable {s n D : ℕ} {κ : ℝ} {row col : E → I} {sign : E → Bool}

theorem exists_of_degree
    (hrow : ∀ b i, (Finset.univ.filter fun e => sign e = b ∧ row e = i).card ≤ D)
    (hcol : ∀ b i, (Finset.univ.filter fun e => sign e = b ∧ col e = i).card ≤ D) :
    Nonempty (SignedMatching D row col sign) := by
  obtain ⟨f, hf⟩ := Matching.exists_signed_matchings sign row col D hrow hcol
  exact ⟨⟨f, hf⟩⟩

variable (M : SignedMatching D row col sign)
variable (R : Repetition s n κ) (w : RegisterSigns I R.r)
variable (a h : ℝ) (u : I → ℝ)

theorem score_eq {r k : ℕ} [Nonempty (Fin r)]
    (B : I → I → Matrix (Fin k) (Fin k) ℝ) :
    Ties.objective a (Mixing.registerField u) (Register.registerMatrix (A := Fin r) B)
      (fun j => Mixing.liftedCoupling (M.f j)) Prod.fst =
        RoundBlocks.siteScore a u row col sign (fun i => B i i) := by
  rw [RegisterScore.register_objective_eq_site_score,
    M.sum (fun i j => Edge.tau (B i i * B j j))]
  rfl

/-- Repeating a projection tuple gives a projection with the same score. -/
theorem attain [Nonempty (Fin R.r)] {k : ℕ} (Q : I → Matrix (Fin k) (Fin k) ℝ)
    (hQ : ∀ i, Edge.IsProjection (Q i)) :
    ∃ P : R.Mat I k, Edge.IsProjection P ∧
      R.objective w a h u M.f Prod.fst P = RoundBlocks.siteScore a u row col sign Q := by
  let B : I → I → Matrix (Fin k) (Fin k) ℝ := fun i _ => Q i
  have hp := RegisterScore.register_isProjection (A := Fin R.r) B hQ
  exact ⟨_, hp, (Mixing.register_penalized_eq R.ρ R.S w.w w.values a h u B M.f Prod.fst hp).trans
    (M.score_eq a u B)⟩

/-- An upper bound on the game polynomial for projection tuples extends
to an upper bound on the penalized objective for arbitrary projections. -/
theorem upper [Nonempty (Fin R.r)] (hκ : 0 < κ)
    (hh : 2 * Fintype.card (Colors D) * (1 + 3 / Real.sqrt κ) ^ 2 ≤ h ^ 2)
    (hne : ∀ e, row e ≠ col e) {k : ℕ} {b : ℝ}
    (hQ : ∀ Q : I → Matrix (Fin k) (Fin k) ℝ, (∀ i, Edge.IsProjection (Q i)) →
      RoundBlocks.siteScore a u row col sign Q ≤ b)
    (P : R.Mat I k) (hP : Edge.IsProjection P) :
    R.objective w a h u M.f Prod.fst P ≤ b := by
  let a₀ := Classical.arbitrary (Fin R.r)
  obtain ⟨B, hX, hXc, hle⟩ := R.objective_le w a h u M.f Prod.fst hκ hh a₀ P hP
  have hc := RegisterScore.register_diagonal_posContraction a₀ B hX hXc
  exact hle.trans ((M.score_eq a u B).le.trans
    (RoundBlocks.siteScore_le_of_projection a u row col sign hne hQ (fun i => B i i)
      (fun i => (hc i).1) (fun i => (hc i).2)))

end SignedMatching
end Capacity
