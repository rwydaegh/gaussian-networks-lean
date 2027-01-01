import Networks.LupinParameters
import Networks.LupinDiscrete

/-!
# Combining finite posterior comparisons

Each local estimate uses doubled nats and separate prices for input
energies. Conditional classes may exceed the original power bounds.
We average the priced inequalities, restore the original power cost,
and choose a class with maximal projection reward.
-/

noncomputable section

namespace Networks.Lupin

open CoreScore Expansion.Projection MeasureTheory Letters.Channel
open scoped BigOperators ENNReal Classical

variable {I J T : Type} [Fintype J] [Fintype T] [LinearOrder T]

def targetRank (u : ℝ) : Vertex J T → ℝ :=
  Sum.elim (fun _ => 1 / (Fintype.card T : ℝ)) (fun _ => u / Fintype.card T)

/-- Physical energy prices expressed in the unit-power coordinates. -/
def unitPriceAt (a b : Split) (u : ℝ) (v : Vertex J T) (user : Bool) : ℝ :=
  let p := (split a b v).a
  let x := targetRank u v
  if user then (1 - (p : ℝ)) / (1 + (1 - (p : ℝ)) / (1 - x))
  else (p : ℝ) / (1 + (p : ℝ) / x)

def unitPrice (a b : Split) (u : ℝ) (i : Sender J T) : ℝ :=
  let j := (Fintype.equivFin (Vertex J T × Bool)).symm i
  unitPriceAt a b u j.1 j.2

/-- The two optimum priced scores in the active and dormant directions. -/
def contact (a b : Split) (u : ℝ) (v : Vertex J T) (y : ℝ) : ℝ :=
  let p := (split a b v).a
  let x := targetRank u v
  y * phi ((p : ℝ) / x) + (1 - y) * phi ((1 - (p : ℝ)) / (1 - x))

def contactReward (G : Layout I J T) {n : ℕ} (a b : Split)
    (u κ : ℝ) (P : Vertex J T → Assignment (Fin n)) : ℝ :=
  (∑ v, contact a b u v (rank (P v))) -
    κ * Expansion.loss (Expansion.edges G.p G.edges) overlap P

omit [Fintype J] [LinearOrder T] in
private theorem pair_at (a b : Split) (u : ℝ) (v : Vertex J T) (y : ℝ) :
    pair (split a b v) (targetRank u v) y =
      contact a b u v y + ∑ user, unitPriceAt a b u v user := by
  simp [pair, contact, unitPriceAt]
  ring

theorem reward_eq_contact_add_prices (G : Layout I J T) {n : ℕ}
    (a b : Split) (u κ : ℝ) (P : Vertex J T → Assignment (Fin n)) :
    reward G u κ a b P =
      contactReward G a b u κ P + ∑ i : Sender J T, unitPrice a b u i := by
  classical
  rw [← Equiv.sum_comp (Fintype.equivFin (Vertex J T × Bool))
    (unitPrice (J := J) (T := T) a b u)]
  simp only [unitPrice, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hlo (c : J × T) :=
    pair_at a b u (Sum.inl c : Vertex J T) (rank (P (.inl c)))
  have hhi (v : T) :=
    pair_at a b u (Sum.inr v : Vertex J T) (rank (P (.inr v)))
  simp only [split, targetRank, Sum.elim_inl, Sum.elim_inr] at hlo hhi
  simp only [reward, contactReward, hlo, hhi, Finset.sum_add_distrib, Fintype.sum_sum_type]
  ring

omit [Fintype J] [LinearOrder T] in
private theorem targetRank_bounds (hN : 1 < Fintype.card T) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1) (v : Vertex J T) :
    0 < targetRank u v ∧ targetRank u v < 1 := by
  have hN' : (1 : ℝ) < Fintype.card T := by exact_mod_cast hN
  have hcard := zero_lt_one.trans hN'
  cases v with
  | inl c =>
    exact ⟨one_div_pos.mpr hcard, (div_lt_one hcard).mpr hN'⟩
  | inr i =>
    exact ⟨div_pos hu hcard, (div_lt_one hcard).mpr (hu'.trans hN')⟩

omit [LinearOrder T] in
theorem unitPrice_nonneg (hN : 1 < Fintype.card T) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (a b : Split) (i : Sender J T) : 0 ≤ unitPrice a b u i := by
  let j := (Fintype.equivFin (Vertex J T × Bool)).symm i
  obtain ⟨hx, hx'⟩ := targetRank_bounds (J := J) hN hu hu' j.1
  have hp := (split a b j.1).pos
  have hp' := (split a b j.1).lt_one
  have hp0 := sub_pos.mpr hp'
  have hx0 := sub_pos.mpr hx'
  change 0 ≤ unitPriceAt a b u j.1 j.2
  unfold unitPriceAt
  split <;> positivity

private theorem weighted_best {C : Type} [Fintype C] (w v : C → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) : ∃ j, (∑ i, w i * v i) ≤ v j := by
  classical
  have hn : Nonempty C := by
    by_contra h
    have : IsEmpty C := not_nonempty_iff.mp h
    simp at hs
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨j, le_trans (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ _)) (hw i))) ?_⟩
  rw [← Finset.sum_mul, hs, one_mul]

/-- Restore the powers in an average of local priced comparisons. -/
theorem score_le_of_posteriors (G : Layout I J T) {n : ℕ} {C : Type} [Fintype C]
    (a b : Split) (u κ : ℝ) (w score error : C → ℝ)
    (energy : C → Sender J T → ℝ)
    (P : C → Vertex J T → Assignment (Fin n))
    (score₀ cost₀ cost₁ : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hprice : ∀ i : Sender J T, 0 ≤ unitPrice (J := J) (T := T) a b u i)
    (henergy : ∀ i, (∑ j, w j * energy j i) ≤ n)
    (hscore : 2 * score₀ ≤ (∑ j, w j * score j) + cost₀)
    (herror : (∑ j, w j * error j) ≤ cost₁)
    (hclass : ∀ j, score j - (∑ i, unitPrice (J := J) (T := T) a b u i * energy j i) ≤
      n * contactReward G a b u κ (P j) + error j) :
    ∃ Q : Vertex J T → Assignment (Fin n),
      score₀ ≤ (n : ℝ) * (reward G u κ a b Q / 2) + (cost₀ + cost₁) / 2 := by
  classical
  have hcost :
      (∑ j, w j * ∑ i, unitPrice (J := J) (T := T) a b u i * energy j i) ≤
        n * ∑ i : Sender J T, unitPrice (J := J) (T := T) a b u i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    calc
      (∑ j, w j * (unitPrice (J := J) (T := T) a b u i * energy j i)) =
          unitPrice (J := J) (T := T) a b u i * ∑ j, w j * energy j i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ n * unitPrice (J := J) (T := T) a b u i := by
        rw [mul_comm (n : ℝ)]
        exact mul_le_mul_of_nonneg_left (henergy i) (hprice i)
  have hmix : (∑ j, w j * score j) ≤
      (n : ℝ) * (∑ j, w j * contactReward G a b u κ (P j)) +
      (∑ j, w j * error j) +
      (∑ j, w j * ∑ i, unitPrice (J := J) (T := T) a b u i * energy j i) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hclass j) (hw j))
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
    have heq : (∑ j, w j * ((n : ℝ) * contactReward G a b u κ (P j))) =
        (n : ℝ) * (∑ j, w j * contactReward G a b u κ (P j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq] at h
    linarith
  obtain ⟨j, hj⟩ := weighted_best w (fun j => contactReward G a b u κ (P j)) hw hs
  have hbest := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  refine ⟨P j, ?_⟩
  rw [reward_eq_contact_add_prices]
  linarith only [hscore, herror, hcost, hmix, hbest]

/-- A priced, one-posterior estimate with small maximal correlation. The
prices multiply the actual input energies. No conditional power ceiling
is required. -/
def LocalPriceComparison (G : Layout I J T) (l : Links) (a b : Split)
    (u κ σ K : ℝ) : Prop := by
  letI : DecidableEq (Sender J T) := fun _ _ => Classical.propDecidable _
  exact ∀ (n : ℕ), 0 < n → ∀ (S : Sender J T → Finset (Space n))
    (p : (∀ i, LupinDiscrete.Alphabet S i) → ℝ),
    p ∈ Posterior.simplex (∀ i, LupinDiscrete.Alphabet S i) →
    LupinPosterior.smallCorrelation (LupinDiscrete.Alphabet S) σ p →
    let Q := (LupinDiscrete.law p).map (LupinDiscrete.embed S)
    ∃ P : Vertex J T → Assignment (Fin n),
      (2 * ∑ i, (channel G l a b).score Q i) -
        (∑ i, unitPrice (J := J) (T := T) a b u i * ∫ z, ‖z i‖ ^ 2 ∂Q) ≤
      n * contactReward G a b u κ P + K * (ScalarIC.totalCorrelation Q).toReal

set_option linter.style.haveILetI false in
/-- Finite posterior decomposition turns the local priced estimate into
the unweighted global comparison with the same edge coefficient. -/
theorem projectionComparison_of_local (G : Layout I J T)
    (hN : 1 < Fintype.card T) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (l : Links) (a b : Split) (κ : ℝ) {σ K : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K)
    (hc : LocalPriceComparison G l a b u κ σ K) :
    let m : ℝ := Fintype.card (Sender J T)
    ProjectionComparison G l u κ ((2 * m * m / σ ^ 2 + K * m) / 2) a b := by
  intro m n hn ν _ hs hp _
  obtain ⟨S, C, _, w, p, hwpos, hw, hq, hsmall, hmix, hinfo, htc⟩ :=
    LupinDiscrete.exists_word_posterior_decomposition ν hs hσ
  letI : DecidableEq (Sender J T) := fun _ _ => Classical.propDecidable _
  let Q : C → Measure (Sender J T → Space n) :=
    fun j => (LupinDiscrete.law (p j)).map (LupinDiscrete.embed S)
  have hmix' : LupinMixture.mix w Q = ν := hmix
  have (j : C) : IsProbabilityMeasure (Q j) := LupinDiscrete.map_law_probability S (hq j)
  have hintegrable (j : C) (i : Sender J T) : Integrable (fun z => ‖z i‖ ^ 2) (Q j) := by
    have := LupinDiscrete.law_probability (hq j)
    exact LupinDiscrete.integrable_map_embed S _ _
  let D := (ScalarIC.totalCorrelation ν).toReal
  let E := fun (j : C) (i : Sender J T) => ∫ z, ‖z i‖ ^ 2 ∂Q j
  let score := fun j => ∑ i, (channel G l a b).score (Q j) i
  let error := fun j => K * (ScalarIC.totalCorrelation (Q j)).toReal
  have hex (j : C) := hc n hn S (p j) (hq j) (hsmall j)
  choose P hP using hex
  have henergy (i : Sender J T) : (∑ j, w j * E j i) ≤ n := by
    change (∑ j, w j * ∫ z, ‖z i‖ ^ 2 ∂Q j) ≤ n
    rw [← LupinMixture.integral_mix w Q hw.1 (fun j => hintegrable j i), hmix']
    simpa [CoreScore.channel, ScalarIC.unit] using (hp i).2
  have hscore := LupinMixture.sum_score_le (channel G l a b) w Q hwpos hw.2 hintegrable
  rw [hmix'] at hscore
  have hscore' : (2 * ∑ i, (channel G l a b).score ν i) ≤
      (∑ j, w j * (2 * score j)) + (2 * m * m / σ ^ 2) * D := by
    have hh : (∑ j, w j * (2 * score j)) = 2 * ∑ j, w j * score j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hh]
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hi : m * LupinMixture.information w Q ≤ m * (m * D / σ ^ 2) :=
      mul_le_mul_of_nonneg_left hinfo hm
    rw [show (2 * m * m / σ ^ 2) * D = 2 * (m * (m * D / σ ^ 2)) by ring]
    change (∑ i, (channel G l a b).score ν i) ≤
      (∑ j, w j * score j) + m * LupinMixture.information w Q at hscore
    linarith only [hscore, hi]
  have herror : (∑ j, w j * error j) ≤ (K * m) * D := by
    calc
      _ = K * ∑ j, w j * (ScalarIC.totalCorrelation (Q j)).toReal := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold error
        ring
      _ ≤ K * (m * D) := mul_le_mul_of_nonneg_left htc hK
      _ = _ := by ring
  obtain ⟨P', hP'⟩ := score_le_of_posteriors G a b u κ w (fun j => 2 * score j) error E P
    (∑ i, (channel G l a b).score ν i) _ _ hw.1 hw.2
    (unitPrice_nonneg hN hu hu' a b) henergy hscore' herror hP
  refine ⟨P', hP'.trans_eq ?_⟩
  dsimp only [m, D]
  ring

/-- The window follows once the one-posterior estimate holds on the price
band, with a retained edge coefficient fixed before the splits. -/
theorem comparisonWindow_of_local (G : Layout I J T)
    (hN : 1 < Fintype.card T) {u ξmax : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hξ : 0 < ξmax) {tmax : ℝ → ℝ}
    (ht : ∀ ξ, 0 < ξ → ξ < ξmax → 0 < tmax ξ)
    (hcomp : ∀ l : Links, LinkWindow l → physicalXi l < ξmax →
      physicalT l < tmax (physicalXi l) → ∃ κ : ℝ, 0 < κ ∧
      ∀ a b : Split, PriceWindow l a (1 / (Fintype.card T : ℝ)) →
        PriceWindow l b (u / (Fintype.card T : ℝ)) →
        ∃ σ K : ℝ, 0 < σ ∧ 0 ≤ K ∧ LocalPriceComparison G l a b u κ σ K) :
    ComparisonWindow G u := by
  obtain ⟨l, hl, hξl, htl⟩ := exists_links hξ ht
  obtain ⟨κ, hκ, hcomparison⟩ := hcomp l hl hξl htl
  obtain ⟨δ, hδ, hold, hread⟩ := exists_rank_price_window l hl hN hu hu'
  refine ⟨l, κ, δ, hκ, hδ, fun a b ha ha' hb hb' => ?_⟩
  obtain ⟨σ, K, hσ, hK, hlocal⟩ := hcomparison a b (hold a ha ha') (hread b hb hb')
  let m : ℝ := Fintype.card (Sender J T)
  exact ⟨(2 * m * m / σ ^ 2 + K * m) / 2, by positivity,
    projectionComparison_of_local G hN hu hu' l a b κ hσ hK hlocal⟩

end Networks.Lupin
