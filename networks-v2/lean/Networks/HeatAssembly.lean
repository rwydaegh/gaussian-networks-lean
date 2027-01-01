import Networks.HeatAverage
import Networks.HeatClipDraft
import Networks.HeatNormalization
import Networks.HeatExperiment
import Networks.HeatCovariancePhysical
import Networks.HeatDensityOutput

/-! From estimates on centered finite Gaussian mixtures to the comparison
for all finite input laws. All constants are chosen before the graph. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin Expansion.Projection MeasureTheory Letters.Channel
open HeatPosterior LupinDiscrete
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}

namespace Experiment

variable (X : Experiment V n Δ ε l T)

private theorem tcOn_total {ι : Type} [Fintype ι] (S : ι → Finset (Space n))
    (p : (∀ j, Alphabet S j) → ℝ)
    (F : Fintype (∀ j, Alphabet S j)) (hp : p ∈ @Posterior.simplex _ F) :
    @tcOn _ ι F (Alphabet S) _ id p Finset.univ =
      (ScalarIC.totalCorrelation ((law p).map (embed S))).toReal := by
  obtain rfl := Subsingleton.elim F (@Pi.instFintype _ (Alphabet S) (Classical.decEq _) _ _)
  rw [tcOn, entOn_univ id Function.injective_id, totalCorrelation_map_law_eq S hp]
  rfl

theorem sum_D_le :
    (∑ i, X.D i) ≤ ((Δ : ℝ) + 1) * (ScalarIC.totalCorrelation X.Q).toReal := by
  have hcover (j : V × Bool) :
      (@Finset.filter V (fun i => j ∈ senders X.E i)
        (fun i => @Finset.decidableMem (V × Bool) (Classical.decEq _) j (senders X.E i))
        Finset.univ).card ≤ Δ + 1 := by
    have he : @Finset.filter V (fun i => j ∈ senders X.E i)
        (fun i => @Finset.decidableMem (V × Bool) (Classical.decEq _) j (senders X.E i))
        Finset.univ = insert j.1 (outgoing X.E j.1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, senders, Finset.mem_product,
        neighborhood, Finset.mem_insert, mem_incoming, mem_outgoing, and_true]
      rw [eq_comm (a := j.1) (b := i)]
    rw [he]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (X.hE.outdegree _) 1)
  have hu := sum_tcOn_le (A := Alphabet X.S) id X.hq (senders X.E) (Δ+1) hcover
  rw [tcOn_total X.S X.q _ X.hq, Nat.cast_add, Nat.cast_one] at hu
  exact hu

def Local (C₀ A₀ : ℝ) : Prop :=
  ∀ (i : V) (α β : ℝ), LupinHeat.Local (X.vertex i α β) (1 / 100) (physicalT l)
    ε (physicalXi l) (sigma ε l T) C₀ A₀ (X.B₀ i) (X.F i) (X.D i)

def assignment (i : V) : Assignment (Fin n) :=
  projections T (fun j => clipCov_posSemidef (1 / 10) ((X.hC j).add (X.hS j)) (X.hC j)) i

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem score_bound {C₀ A₀ : ℝ} (p : V → DraftPower) (x : V → ℝ)
    (hprice : ∀ i, DraftPriceWindow l (p i) (x i) T)
    (hC₀ : 0 ≤ C₀)
    (hsmall : LupinHeat.localCost (1 / 100) C₀ * ε * (20 + 20 * (Δ : ℝ)) ≤
      draftLossCoeff (heatLoss A₀) (1 / 32) / 2)
    (hloc : X.Local C₀ A₀) :
    (∑ i, (X.vertex i (draftPriceA l (p i) (x i)) (draftPriceB l (p i) (x i))).score) ≤
      (n : ℝ) * contactReward X.E l p x (edgeReserve A₀ l T) X.assignment +
        classCost Δ C₀ ε l T * (ScalarIC.totalCorrelation X.Q).toReal := by
  let v (i : V) := X.vertex i (draftPriceA l (p i) (x i)) (draftPriceB l (p i) (x i))
  have hc (i : V) : |firstContact l p x i / physicalR l - T| ≤ physicalT l ^ 2 * T := by
    rw [firstContact_div]
    exact (hprice i).activeA
  have hz (i : V) : |secondContact l p x i - T| ≤ physicalT l ^ 2 * T :=
    (hprice i).activeB
  have hg (i : V) : (v i).gaussian = gaussianScore (physicalR l)
      (1 / (physicalR l + firstContact l p x i)) (1 / (1 + secondContact l p x i))
      (X.C i) (X.S₂ i) (physicalT l • X.Z i) := by
    rw [firstContact_price, secondContact_price]
    exact localVertex_gaussian _ _ _ _ _ _ _ _ _ _
  rw [contactReward_eq X.hn]
  exact compare_with_covariance_clipping X.hE X.reg (X := v) (B := X.B₀) (F := X.F)
    (C := X.C) (S := X.S₂) (H := X.H) (D := X.D) (c := firstContact l p x)
    (z := secondContact l p x) (A := A₀) (TC := (ScalarIC.totalCorrelation X.Q).toReal)
    hc hz X.hC X.hS X.hH (fun i => (X.covariance_bounds i).1)
    (fun i => (X.covariance_bounds i).2) (fun _ => rfl) hg (fun _ => rfl)
    (fun _ => rfl) hC₀ X.e_nonneg hsmall X.sum_D_le (fun i => hloc i _ _)

end Experiment

/-- Uniform local Gaussian estimates. The finite posterior and all four
actual entropy values are part of the definitions. -/
def LocalEstimates : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ → ∃ R C₀ A₀ : ℝ, 0 < R ∧ 0 ≤ C₀ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} {ε : ℝ} {l : Links} {T : ℝ},
      ε ≤ R → ∀ X : Experiment V n Δ ε l T, X.Local C₀ A₀

/-- A common choice of decidable equality on the sender pairs does not
affect the finite weighted law or its correlation conditions. -/
private def admissible (E : Finset (V × V)) (S : V × Bool → Finset (Space n))
    (q : (∀ j, Alphabet S j) → ℝ) (σ : ℝ) (dec : DecidableEq (V × Bool)) : Prop :=
  letI : DecidableEq (V × Bool) := dec
  q ∈ Posterior.simplex (∀ j, Alphabet S j) ∧
    ∀ (i : V) (j : V × Bool), j ∈ senders E i →
      SmallCorrelation σ q (fun ω => ω j) (proj id ((senders E i).erase j))

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem classPriceWindow_of_local {C₀ A₀ : ℝ} (reg : Regime Δ ε l T)
    (E : Finset (V × V)) (hE : Bounded Δ E) (p : V → DraftPower) (x : V → ℝ)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    (hprice : ∀ i, DraftPriceWindow l (p i) (x i) T)
    (hC₀ : 0 ≤ C₀)
    (hsmall : LupinHeat.localCost (1 / 100) C₀ * ε * (20 + 20 * (Δ : ℝ)) ≤
      draftLossCoeff (heatLoss A₀) (1 / 32) / 2)
    (hloc : ∀ {n : ℕ}, ∀ X : Experiment V n Δ ε l T, X.Local C₀ A₀) :
    ClassPriceWindow E l p x (edgeReserve A₀ l T) (sigma ε l T) (classCost Δ C₀ ε l T) := by
  intro n hn S q hq hcorr
  have ha : admissible E S q (sigma ε l T) (inferInstance : DecidableEq (V × Bool)) := by
    rw [Subsingleton.elim (inferInstance : DecidableEq (V × Bool)) (Classical.decEq _)]
    exact ⟨hq, hcorr⟩
  let X : Experiment V n Δ ε l T :=
    ⟨hn, reg, E, hE, S, q, ha.1, wordEmit S q l p, mean_wordEmit S q ha.1 l p, ha.2⟩
  refine ⟨X.assignment, ?_⟩
  exact (physicalScore_le_localVertex S q ha.1 E hE l p x hx hx' X.Z X.w).trans
    (X.score_bound p x hprice hC₀ hsmall (hloc X))

/-- The order of all graph, channel, contact and posterior choices in
the finite-law comparison. -/
theorem comparison_of_local (h : LocalEstimates) : Comparison := by
  intro Δ hΔ
  obtain ⟨R,C₀,A₀,hR,hC₀,hloc⟩ := h Δ hΔ
  obtain ⟨ε,he,heR,he',hsmall⟩ := exists_tolerance Δ (A := A₀)
    (M := 20 + 20 * (Δ : ℝ)) hR hC₀ (by positivity)
  refine ⟨ε, he, ?_⟩
  intro l hl hξ ht T hT hT'
  have reg : Regime Δ ε l T := ⟨hΔ,he,he',hl,hξ,ht,hT,hT'⟩
  have hK : 0 ≤ classCost Δ C₀ ε l T := classCost_nonneg hC₀
  refine ⟨edgeReserve A₀ l T, _, edgeReserve_pos A₀ hl hT,
    averageCost_nonneg Δ (sigma ε l T) hK,
    window_of_class l T _ reg.sigma_pos hK ?_⟩
  intro V _ _ E hE p x hx hx' hprice
  exact classPriceWindow_of_local reg E hE p x hx hx' hprice hC₀ hsmall
    (fun X => hloc heR X)

end Networks.Heat
