import Networks.HeatAverageDefs
import Networks.HeatCovarianceMeasure
import Networks.HeatCovarianceCentering
import Networks.HeatVertex
import Networks.HeatDensityWhite

/-! The physical score of a finite posterior is bounded above by the sum of
the centered finite-mixture scores at its vertices. -/

noncomputable section

open scoped BigOperators
open MeasureTheory Letters.Channel Networks.Posterior
open Networks.CoreScore.LupinNormalization

namespace Networks.Heat

open CoreScore Lupin LupinDiscrete

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

variable (S : V × Bool → Finset (Space n))

/-- The physical word emitted by one sender in a centered posterior. -/
def wordEmit (q : (∀ j, Alphabet S j) → ℝ) (l : Links) (p : V → DraftPower)
    (j : V × Bool) (a : Alphabet S j) : Space n :=
  (draftInputScale l p j : ℝ) • a.val -
    mean q (fun ω => (draftInputScale l p j : ℝ) • (ω j).val)

omit [Fintype V] [DecidableEq V] in
private theorem physicalPrice_nonneg (l : Links) (p : V → DraftPower) (x : V → ℝ)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1) (j : V × Bool) :
    0 ≤ physicalPrice l p x j := by
  rcases j with ⟨i, _ | _⟩
  · simp only [physicalPrice, Bool.false_eq_true, ite_false, draftPriceA, draftFirstSNR, physicalR]
    have hi := hx i
    positivity
  · simp only [physicalPrice, ite_true, draftPriceB, draftSecondSNR, draftPowerB, physicalR]
    have hi : 0 < 1 - x i := sub_pos.mpr (hx' i)
    positivity

private theorem noiseEntropy_map_eq {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (g : Ω → Y) (hg : Measurable g)
    (X : Y → Space n) (hX : Measurable X) (s : ℝ) :
    noiseEntropy (μ.map g) X s = noiseEntropy μ (X ∘ g) s := by
  have hd (y : Space n) : noiseDensity (μ.map g) X s y = noiseDensity μ (X ∘ g) s y := by
    have hm : Measurable (fun z => Letters.GaussianList.pdf 1 (s⁻¹ • y - s⁻¹ • X z)) :=
      (Letters.GaussianList.continuous_pdf 1).measurable.comp
        (measurable_const.sub (hX.const_smul s⁻¹))
    unfold noiseDensity Letters.Smoothed.density
    rw [integral_map hg.aemeasurable hm.aestronglyMeasurable]
    rfl
  simp only [noiseEntropy, hd]

theorem mean_wordEmit (q : (∀ j, Alphabet S j) → ℝ) (hq : q ∈ simplex _)
    (l : Links) (p : V → DraftPower) (j : V × Bool) :
    mean q (fun ω => wordEmit S q l p j (ω j)) = 0 :=
  mean_center q (fun ω => draftWords l p (embed S ω) j) hq.2

omit [Fintype V] [DecidableEq V] in
private theorem measurable_draftWord (l : Links) (p : V → DraftPower) (j : V × Bool) :
    Measurable (fun z : V × Bool → Space n => draftWords l p z j) := by
  exact (measurable_pi_apply j).const_smul (draftInputScale l p j : ℝ)

private theorem physicalScore_map_center (q : (∀ j, Alphabet S j) → ℝ)
    (E : Finset (V × V)) (l : Links) (p : V → DraftPower) (j : V × Bool) :
    let Q := (law q).map (embed S)
    let w := fun ω k => wordEmit S q l p k (ω k)
    let s := (draftNoiseScale l j : ℝ)
    draftPhysicalScore (incoming E) l p Q j =
      noiseEntropy (law q) (fun ω => draftSignal (incoming E) l (w ω) j) s -
        noiseEntropy (law q) (fun ω => draftInterference (incoming E) l (w ω) j) s := by
  let w₀ := fun ω => draftWords l p (embed S ω)
  have he (k : V × Bool) : Measurable (fun z : V × Bool → Space n => draftWords l p z k) :=
    measurable_draftWord l p k
  have hs : Measurable (fun z : V × Bool → Space n => draftSignal (incoming E) l (draftWords l p z) j) :=
    Finset.measurable_sum _ fun k _ => (he k).const_smul (draftRawGain (incoming E) l j k : ℝ)
  have hi : Measurable (fun z : V × Bool → Space n =>
      draftInterference (incoming E) l (draftWords l p z) j) :=
    hs.sub ((he j).const_smul (draftRawGain (incoming E) l j j : ℝ))
  have hm := (embed_measurableEmbedding S).measurable
  have hc := physicalEntropies_center E l (law q) q w₀ j
  dsimp only at hc ⊢
  rw [draftPhysicalScore, noiseEntropy_map_eq _ _ hm _ hs, noiseEntropy_map_eq _ _ hm _ hi]
  exact congrArg₂ (· - ·) hc.1.symm hc.2.symm

/-- Centering preserves each physical output entropy and weakly decreases
the total priced energy. The normalization constants cancel in each pair. -/
theorem physicalScore_le_localVertex
    (q : (∀ j, Alphabet S j) → ℝ) (hq : q ∈ simplex _)
    (E : Finset (V × V)) {Δ : ℕ} (hE : Bounded Δ E) (l : Links) (p : V → DraftPower)
    (x : V → ℝ) (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    (Z : V → Matrix (Fin n) (Fin n) ℝ) (w : V → ℝ) :
    let Q := (law q).map (embed S)
    let A := fun i ω => wordEmit S q l p (i, false) (ω (i, false))
    let B := fun i ω => wordEmit S q l p (i, true) (ω (i, true))
    2 * (∑ j, draftPhysicalScore (incoming E) l p Q j) -
      (∑ j, physicalPrice l p x j * ∫ z, ‖draftWords l p z j‖ ^ 2 ∂Q) ≤
    ∑ i, (localVertex q (A i) (B i) (interferenceWord E (physicalXi l) A B i)
      (physicalR l) (physicalT l) (draftPriceA l (p i) (x i)) (draftPriceB l (p i) (x i))
      (Z i) (w i)).score := by
  let Ω := ∀ j, Alphabet S j
  let Q := (law q).map (embed S)
  let W : Ω → V × Bool → Space n := fun ω j => wordEmit S q l p j (ω j)
  let A : V → Ω → Space n := fun i ω => W ω (i, false)
  let B : V → Ω → Space n := fun i ω => W ω (i, true)
  let L : V → Ω → Space n := fun i => interferenceWord E (physicalXi l) A B i
  let v (i : V) := localVertex q (A i) (B i) (L i)
    (physicalR l) (physicalT l) (draftPriceA l (p i) (x i)) (draftPriceB l (p i) (x i)) (Z i) (w i)
  let raw (j : V × Bool) (ω : Ω) := draftWords l p (embed S ω) j
  let energy (j : V × Bool) := ∫ z, ‖draftWords l p z j‖ ^ 2 ∂Q
  let score (j : V × Bool) := draftPhysicalScore (incoming E) l p Q j
  have he (j : V × Bool) : power q (raw j) = energy j :=
    power_map_integral q hq (embed S) (embed_measurableEmbedding S).measurable
      (fun z => draftWords l p z j) (measurable_draftWord l p j)
  have hpow (j : V × Bool) : power q (fun ω => W ω j) ≤ energy j := by
    rw [← he j]
    exact power_center_le q (raw j) hq.2
  have hnoise : 0 < (l.noise : ℝ) := by exact_mod_cast l.noise_pos
  have hwhite (X : Ω → Space n) {s : ℝ} (hs : 0 < s) :=
    h0_mixtureDensity_white X hs hq.1 hq.2
  have hscore (i : V) : 2 * (score (i, true) + score (i, false)) =
      (v i).hV - (v i).hN + (v i).hY - (v i).hW := by
    have ha := physicalScore_map_center S q E l p (i, false)
    have hb := physicalScore_map_center S q E l p (i, true)
    change score (i, false) =
      noiseEntropy (law q) (fun ω => draftSignal (incoming E) l (W ω) (i, false)) (l.noise : ℝ) -
        noiseEntropy (law q) (fun ω => draftInterference (incoming E) l (W ω) (i, false)) (l.noise : ℝ) at ha
    change score (i, true) =
      noiseEntropy (law q) (fun ω => draftSignal (incoming E) l (W ω) (i, true)) 1 -
        noiseEntropy (law q) (fun ω => draftInterference (incoming E) l (W ω) (i, true)) 1 at hb
    simp_rw [draftSignal_false_eq E hE l W i, draftInterference_false_eq E hE l W i] at ha
    simp_rw [draftSignal_true_eq E l W i, draftInterference_true_eq E l W i] at hb
    change score (i, false) =
      noiseEntropy (law q) (fun ω => A i ω + Real.sqrt (physicalT l) • L i ω) (l.noise : ℝ) -
        noiseEntropy (law q) (fun ω => Real.sqrt (physicalT l) • L i ω) (l.noise : ℝ) at ha
    change score (i, true) =
      noiseEntropy (law q) (fun ω => A i ω + B i ω) 1 -
        noiseEntropy (law q) (A i) 1 at hb
    have hv := hwhite (fun ω => A i ω + Real.sqrt (physicalT l) • L i ω) hnoise
    have hn := hwhite (fun ω => Real.sqrt (physicalT l) • L i ω) hnoise
    have hy := hwhite (fun ω => A i ω + B i ω) (show (0 : ℝ) < 1 by norm_num)
    have hw := hwhite (A i) (show (0 : ℝ) < 1 by norm_num)
    simp only [one_pow, one_smul] at hy hw
    change 2 * (score (i, true) + score (i, false)) =
      h0 (mixtureDensity q (fun ω => A i ω + Real.sqrt (physicalT l) • L i ω) (physicalR l • 1)) -
      h0 (mixtureDensity q (fun ω => Real.sqrt (physicalT l) • L i ω) (physicalR l • 1)) +
      h0 (mixtureDensity q (fun ω => A i ω + B i ω) 1) - h0 (mixtureDensity q (A i) 1)
    rw [physicalR, hv, hn, hy, hw, ha, hb]
    ring
  have hprice (i : V) : (v i).price ≤
      physicalPrice l p x (i, true) * energy (i, true) + physicalPrice l p x (i, false) * energy (i, false) := by
    change draftPriceA l (p i) (x i) * (covariance q (A i)).trace +
      draftPriceB l (p i) (x i) * (covariance q (B i)).trace ≤ _
    rw [trace_covariance_of_mean_zero q (A i) (mean_wordEmit S q hq l p (i, false)),
      trace_covariance_of_mean_zero q (B i) (mean_wordEmit S q hq l p (i, true))]
    rw [add_comm]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hpow (i, true)) (physicalPrice_nonneg l p x hx hx' (i, true)))
      (mul_le_mul_of_nonneg_left (hpow (i, false)) (physicalPrice_nonneg l p x hx hx' (i, false)))
  change 2 * (∑ j, score j) - (∑ j, physicalPrice l p x j * energy j) ≤ ∑ i, (v i).score
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [hscore i, LupinHeat.Vertex.score]
    exact sub_le_sub_left (hprice i) _

end Networks.Heat
