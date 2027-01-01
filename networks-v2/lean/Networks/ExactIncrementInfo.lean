import Networks.AccountingCut
import Letters.ChannelInfo
import Letters.RowCaps

/-! Information gained by appending an independent Gaussian observation. -/

noncomputable section

namespace Networks.Exact.Phys

open MeasureTheory ProbabilityTheory InformationTheory
open Letters.Channel Letters.ScoreTest Letters.Smoothed Letters.OutputDivergence
open scoped ENNReal

variable {Ω A B U : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace U] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

private theorem noisy_info {L : Ω → A} {S Z : Ω → Space n}
    (hL : Measurable L) (hS : Measurable S) (hZ : Measurable Z)
    (hz : μ.map Z = stdGaussian (Space n)) (hind : IndepFun (fun w => (L w, S w)) Z μ)
    (henergy : Integrable (fun w => ‖S w‖ ^ 2) μ) :
    let I := info μ L (fun w => S w + Z w)
    I ≠ ∞ ∧ I.toReal = entropy μ S - entropyGiven μ L S := by
  let T := fun z : (A × Space n) × Space n => (z.1.1, z.1.2 + z.2)
  have ht : Measurable T := by unfold T; fun_prop
  have hm := hind.map_prod_eq_prod_map_map (hL.prodMk hS).aemeasurable hZ.aemeasurable
  have hj : μ.map (fun w => (L w, S w + Z w)) =
      (μ.prod (stdGaussian (Space n))).map (fun p => (L p.1, S p.1 + p.2)) := by
    calc
      _ = ((μ.map (fun w => (L w, S w))).prod (μ.map Z)).map T := by
        rw [← hm, Measure.map_map ht ((hL.prodMk hS).prodMk hZ)]
        rfl
      _ = _ := by
        have hp := Measure.map_prod_map μ (stdGaussian (Space n)) (hL.prodMk hS) measurable_id
        rw [Measure.map_id] at hp
        rw [hz, hp, Measure.map_map ht ((hL.prodMk hS).prodMap measurable_id)]
        rfl
  have ho : μ.map (fun w => S w + Z w) =
      (μ.prod (stdGaussian (Space n))).map (fun p => S p.1 + p.2) := by
    have he := congrArg Measure.snd hj
    have h₀ : Measurable (fun w => S w + Z w) := hS.add hZ
    have h₁ : Measurable (fun p : Ω × Space n => S p.1 + p.2) :=
      (hS.comp measurable_fst).add measurable_snd
    have hL' : Measurable (fun p : Ω × Space n => L p.1) := hL.comp measurable_fst
    rwa [Measure.snd_map_prodMk hL h₀, Measure.snd_map_prodMk hL' h₁] at he
  unfold info
  rw [hj, ho]
  exact labelled_klDiv hL hS henergy

theorem noisy_append_info [StandardBorelSpace A] [Nonempty A]
    {F : Ω → A} {L : Ω → B} {S Z : Ω → Space n} {f : B → U}
    (hF : Measurable F) (hL : Measurable L) (hS : Measurable S) (hZ : Measurable Z)
    (hf : Measurable f) (hz : μ.map Z = stdGaussian (Space n))
    (hind : IndepFun (fun w => ((L w, F w), S w)) Z μ)
    (henergy : Integrable (fun w => ‖S w‖ ^ 2) μ) (hold : info μ F L ≠ ∞) :
    let I := info μ F (fun w => (L w, S w + Z w))
    I ≠ ∞ ∧ I.toReal - (info μ F L).toReal ≤ entropyGiven μ (f ∘ L) S - noise n := by
  have hLZ : IndepFun (fun w => (L w, S w)) Z μ :=
    hind.comp (measurable_fst.fst.prodMk measurable_snd) measurable_id
  have h₁ := noisy_info hL hS hZ hz hLZ henergy
  have h₂ := noisy_info (hL.prodMk hF) hS hZ hz hind henergy
  have hR : Measurable (fun w => S w + Z w) := hS.add hZ
  have hc := Accounting.KL.info_regroup μ hF hR hL
  have hall : info μ F (fun w => (L w, S w + Z w)) ≠ ∞ := by
    have hsum := ENNReal.add_ne_top.mpr ⟨hold, h₂.1⟩
    rw [← hc, ENNReal.add_ne_top] at hsum
    exact hsum.1
  have hreal := congrArg ENNReal.toReal hc
  rw [ENNReal.toReal_add hall h₁.1, ENNReal.toReal_add hold h₂.1, h₁.2, h₂.2] at hreal
  refine ⟨hall, ?_⟩
  have href := entropyGiven_refinement hL hS henergy hf
  have hnoise : noise n ≤ entropyGiven μ (fun w => (L w, F w)) S :=
    noise_le_entropyGiven (hL.prodMk hF) hS henergy
  linarith only [hreal, href, hnoise]

end Networks.Exact.Phys
