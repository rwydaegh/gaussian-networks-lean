import Networks.HeatAveragePrice
import Networks.HeatAverageMix
import Networks.HeatLocalGraph
import Networks.HeatPosteriorWord

/-! Averaging the class estimates with a degree-dependent information budget. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin HeatPosterior MeasureTheory Letters.Channel

variable {V : Type} [Fintype V] [DecidableEq V]

local instance : DecidableEq (V × Bool) := Classical.decEq _

/-- The comparison needed for one class of the colored finite posterior.
It is stated on each finite alphabet and has no within-class power ceiling. -/
def ClassPriceWindow (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (x : V → ℝ) (κ σ K : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (S : V × Bool → Finset (Space n))
    (q : (∀ i, LupinDiscrete.Alphabet S i) → ℝ),
    q ∈ Posterior.simplex (∀ i, LupinDiscrete.Alphabet S i) →
    (∀ (j : V) (i : V × Bool), i ∈ senders E j →
      SmallCorrelation σ q (fun z => z i) (proj id ((senders E j).erase i))) →
    ClassPricedComparison E l p x κ K ((LupinDiscrete.law q).map (LupinDiscrete.embed S))

/-- The class information cost in ordinary nats, plus half the doubled
class comparison error. Both contributions are uniform over graph sizes. -/
def averageCost (Δ : ℕ) (σ K : ℝ) : ℝ :=
  2 * ((Δ + 1 : ℕ) : ℝ) * ((posteriorFactor Δ : ℝ) / σ ^ 2 + 1) +
    K * (posteriorFactor Δ : ℝ) / 2

theorem averageCost_nonneg (Δ : ℕ) (σ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ averageCost Δ σ K := by
  unfold averageCost
  positivity

/-- A comparison for each class with small local maximal correlation
implies the finite-law comparison with the same edge coefficient. -/
theorem finiteComparison_of_class {Δ : ℕ} (E : Finset (V × V)) (hE : Bounded Δ E)
    (l : Links) (p : V → DraftPower) (x : V → ℝ) (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    (κ : ℝ) {σ K : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K) (hc : ClassPriceWindow E l p x κ σ K) :
    FiniteComparison E l p x κ (averageCost Δ σ K) := by
  intro n hn ν _ hs havg _
  obtain ⟨S, C, _, w, q, hwpos, hw, hq, hsmall, hmix, hinfo, htc⟩ :=
    HeatPosterior.exists_word_posterior_decomposition E hE ν hs hσ
  let Q : C → Measure (V × Bool → Space n) :=
    fun j => (LupinDiscrete.law (q j)).map (LupinDiscrete.embed S)
  have hmix' : LupinMixture.mix w Q = ν := hmix
  have (j : C) : IsProbabilityMeasure (Q j) := LupinDiscrete.map_law_probability S (hq j)
  have hp (j : C) (i : V × Bool) : Integrable (fun z => ‖z i‖ ^ 2) (Q j) := by
    have := LupinDiscrete.law_probability (hq j)
    exact LupinDiscrete.integrable_map_embed S _ _
  let D := (ScalarIC.totalCorrelation ν).toReal
  let mult : ℝ := ((Δ + 1 : ℕ) : ℝ)
  let A : ℝ := (posteriorFactor Δ : ℝ) / σ ^ 2
  let B : ℝ := (posteriorFactor Δ : ℝ)
  have hI : LupinMixture.information w Q ≤ A * D := calc
    _ ≤ (posteriorFactor Δ : ℝ) * D / σ ^ 2 := hinfo
    _ = _ := by unfold A; ring
  have hlocal : (∑ i, LupinMixture.information w (fun j =>
      (Q j).map (restrictWords (senders E i)))) ≤ mult * (LupinMixture.information w Q + D) := by
    simpa only [D, ← hmix'] using sum_senders_information_le hE S w q hwpos hw.2 hq
  have hlocal' : (∑ i, LupinMixture.information w (fun j =>
      (Q j).map (restrictWords (senders E i)))) ≤ mult * (A + 1) * D := by
    calc
      _ ≤ mult * (LupinMixture.information w Q + D) := hlocal
      _ ≤ mult * (A * D + D) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hI _) (by unfold mult; positivity)
      _ = _ := by ring
  let H := draftChannel (incoming E) l p
  have hscore : (∑ i, H.score (LupinMixture.mix w Q) i) ≤
      (∑ j, w j * ∑ i, H.score (Q j) i) + 2 * mult * (A + 1) * D := by
    refine (sum_score_le_local E l p w Q hwpos hw.2 hp).trans ?_
    apply add_le_add_right
    rw [show 2 * mult * (A + 1) * D = 2 * (mult * (A + 1) * D) by ring]
    exact mul_le_mul_of_nonneg_left hlocal' (by norm_num)
  have hcost : (∑ j, w j * (K * (ScalarIC.totalCorrelation (Q j)).toReal)) ≤ K * B * D := calc
    _ = K * ∑ j, w j * (ScalarIC.totalCorrelation (Q j)).toReal := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ K * (B * D) := mul_le_mul_of_nonneg_left htc hK
    _ = _ := by ring
  obtain ⟨P, hP⟩ := score_le_of_classes E l p x hx hx' κ K w Q hw.1 hw.2 hp
    (fun j => hc n hn S (q j) (hq j) (hsmall j)) (hmix'.symm ▸ havg) _ _ hscore hcost
  rw [hmix'] at hP
  refine ⟨P, hP.trans_eq ?_⟩
  dsimp only [mult, A, B, D, averageCost]
  ring

/-- A uniform class estimate yields the bounded-degree window for the
physical channel. -/
theorem window_of_class {Δ : ℕ} (l : Links) (T κ : ℝ) {σ K : ℝ}
    (hσ : 0 < σ) (hK : 0 ≤ K)
    (hc : ∀ {V : Type} [Fintype V] [DecidableEq V] (E : Finset (V × V)),
      Bounded Δ E → ∀ (p : V → DraftPower) (x : V → ℝ),
      (∀ i, 0 < x i) → (∀ i, x i < 1) →
      (∀ i, DraftPriceWindow l (p i) (x i) T) → ClassPriceWindow E l p x κ σ K) :
    Window Δ l T κ (averageCost Δ σ K) := by
  intro V _ _ E hE p x hx hx' hprice
  exact finiteComparison_of_class E hE l p x hx hx' κ hσ hK (hc E hE p x hx hx' hprice)

end Networks.Heat
