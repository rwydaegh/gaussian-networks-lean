import Networks.HeatCovarianceInterference
import Networks.HeatCovarianceCorrelation

/-! The neighborhood posterior guarantee implies the covariance comparison
for the physical interference formed from the decoded word vectors. -/

noncomputable section

open scoped BigOperators
open Finset Matrix Letters.Channel
open Networks.HeatPosterior

namespace Networks.Heat

universe u

variable {Ω : Type u} {ι : Type*} [Fintype Ω] [DecidableEq ι] {n : ℕ}

theorem pairwiseCovarianceBound_of_localCorrelation
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω = 1) {σ : ℝ} (hσ : 0 ≤ σ)
    (A : ι → Type u) [∀ j, Fintype (A j)] (X : Ω → ∀ j, A j)
    (s t : Finset ι) (hst : s ⊆ t) (emit : ∀ j, A j → Space n)
    (hcorr : ∀ j ∈ t, SmallCorrelation σ p (fun ω => X ω j) (fun ω (k : t.erase j) => X ω k)) :
    PairwiseCovarianceBound p σ s (fun j ω => emit j (X ω j)) := by
  intro i hi j hj hij x
  let k : t.erase i := ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hst hj⟩⟩
  exact smallCorrelation_component_cross hp hnorm hσ
    (fun ω => X ω i) (fun ω (k : t.erase i) => X ω k) (hcorr i (hst hi))
    (emit i) (fun z => emit j (z k)) x

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Comparison of the posterior interference covariance with the covariance
obtained by taking the posterior marginals independently. -/
theorem interferenceCovarianceComparison_of_localCorrelation
    (E : Finset (V × V)) {Δ : ℕ} (hE : Bounded Δ E) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω = 1) {σ ξ : ℝ} (hσ : 0 ≤ σ) (hξ : 0 ≤ ξ)
    (A : V × Bool → Type u) [∀ j, Fintype (A j)] (X : Ω → ∀ j, A j)
    (emit : ∀ j, A j → Space n) (i : V)
    (hcorr : ∀ j ∈ senders E i,
      SmallCorrelation σ p (fun ω => X ω j) (fun ω (k : (senders E i).erase j) => X ω k)) :
    let a := fun j ω => emit (j, false) (X ω (j, false))
    let b := fun j ω => emit (j, true) (X ω (j, true))
    let T := covariance p (interferenceWord E ξ a b i)
    let T₀ := independentInterferenceCovariance E p ξ a b i
    let κ := 1 - ((Δ : ℝ) + 1) * σ
    (T - κ • T₀).PosSemidef ∧ ((2 - κ) • T₀ - T).PosSemidef := by
  dsimp only
  apply interferenceCovarianceComparison E hE p hp hσ hξ
  let scaled (j : V × Bool) (x : A j) :=
    if j.2 then emit j x else Real.sqrt ξ • emit j x
  have hscaled :
      interferenceTerm ξ (fun j ω => emit (j, false) (X ω (j, false)))
        (fun j ω => emit (j, true) (X ω (j, true))) =
      fun j ω => scaled j (X ω j) := by
    funext j ω
    rcases j with ⟨j, _ | _⟩ <;> rfl
  rw [hscaled]
  exact pairwiseCovarianceBound_of_localCorrelation p hp hnorm hσ A X
    (interferenceSources E i) (senders E i) (interferenceSources_subset E i) scaled hcorr

end Networks.Heat
