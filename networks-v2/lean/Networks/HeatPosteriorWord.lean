import Networks.HeatPosterior
import Networks.HeatPosteriorColor
import Networks.LupinDiscrete

/-! The colored posterior of an ambient finite-support word law. -/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory

namespace Networks.HeatPosterior

open LupinDiscrete

variable {V : Type} [Fintype V] [DecidableEq V]
variable {W : V × Bool → Type} [∀ i, MeasurableSpace (W i)]
  [∀ i, MeasurableSingletonClass (W i)]

local instance : DecidableEq (V × Bool) := Classical.decEq _

/-- There is a common finite posterior whose conditional laws have small maximal
correlation in each local sender set. Its total-correlation and information
budgets are uniform over networks of the same maximum degree. -/
theorem exists_word_posterior_decomposition {Δ : ℕ} (E : Finset (V × V))
    (hE : Heat.Bounded Δ E) (μ : Measure (∀ i, W i)) [IsProbabilityMeasure μ]
    (hμ : ∃ T : Set (∀ i, W i), T.Finite ∧ ∀ᵐ x ∂μ, x ∈ T) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (S : ∀ i, Finset (W i)) (κ : Type) (_ : Fintype κ) (w : κ → ℝ)
      (q : κ → (∀ i, Alphabet S i) → ℝ),
      (∀ k, 0 < w k) ∧ w ∈ Posterior.simplex κ ∧
      (∀ k, q k ∈ Posterior.simplex (∀ i, Alphabet S i)) ∧
      (∀ k (j : V) (i : V × Bool), i ∈ Heat.senders E j →
        SmallCorrelation σ (q k) (fun x => x i) (proj id ((Heat.senders E j).erase i))) ∧
      LupinMixture.mix w (fun k => (law (q k)).map (embed S)) = μ ∧
      LupinMixture.information w (fun k => (law (q k)).map (embed S)) ≤
        (posteriorFactor Δ : ℝ) * (ScalarIC.totalCorrelation μ).toReal / σ ^ 2 ∧
      (∑ k, w k * (ScalarIC.totalCorrelation ((law (q k)).map (embed S))).toReal) ≤
        (posteriorFactor Δ : ℝ) * (ScalarIC.totalCorrelation μ).toReal := by
  obtain ⟨S, p, hp, hm⟩ := exists_finite_alphabet μ hμ
  obtain ⟨color, hcolor⟩ := exists_sender_coloring E hE
  obtain ⟨κ, _, w, q, hwpos, hw, hq, he, hc, _, hi, ht⟩ :=
    exists_local_posterior_decomposition (id : (∀ i, Alphabet S i) → ∀ i, Alphabet S i)
      color (Heat.senders E) hcolor Function.injective_id hσ hp
  have hqsum : (fun x => ∑ k, w k * q k x) = p := by
    funext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he x
  have hpTC : (ScalarIC.totalCorrelation μ).toReal = totalCorrelation id p := by
    rw [← hm, totalCorrelation_map_law_eq S hp]
    rfl
  have hconst : (Fintype.card (Fin (1 + (Δ + 1) * (2 * Δ + 1))) : ℝ) + 1 =
      (posteriorFactor Δ : ℝ) := by
    simp [posteriorFactor, Nat.cast_add]
    ring
  rw [hconst] at hi ht
  refine ⟨S, κ, ‹Fintype κ›, w, q, hwpos, hw, hq, hc, ?_, ?_, ?_⟩
  · rw [mix_map_law S w q hw.1 hq, hqsum, hm]
  · rw [information_map_law_mix S w q hwpos hw.2 hq, hqsum, hpTC]
    exact hi
  · simp_rw [totalCorrelation_map_law_eq S (hq _), hpTC]
    exact ht

end Networks.HeatPosterior
