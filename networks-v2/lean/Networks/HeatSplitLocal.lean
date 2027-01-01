import Networks.HeatExperiment
import Networks.AccountingKL
import Networks.CoreKL

/-! Each Gaussian noise share uses a separate coordinate of the local
posterior. Rescaling and centering that coordinate cannot increase the
total correlation available in the neighborhood. -/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory InformationTheory LupinDiscrete Letters.Channel
open scoped ENNReal Classical

private theorem select_tc {ι κ E : Type} [Fintype ι] [Fintype κ] [MeasurableSpace E]
    (μ : Measure (ι → E)) [IsProbabilityMeasure μ]
    (f : κ → ι) (hf : Function.Injective f) :
    ScalarIC.totalCorrelation (μ.map (fun x i => x (f i))) ≤ ScalarIC.totalCorrelation μ := by
  change klDiv _ (Accounting.KL.product _) ≤ klDiv μ (Accounting.KL.product μ)
  rw [Accounting.KL.tc_reindex μ f hf]
  exact klDiv_map_le μ _ (Accounting.KL.measurable_pick _)

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

section
local instance : DecidableEq (V × Bool) := Classical.decEq _

set_option maxHeartbeats 800000 in
/-- At most one word per neighboring vertex is used. Each selected word
may be transformed separately, even by a zero gain. -/
theorem select_local_tc (E : Finset (V × V)) (U : V × Bool → Finset (Space n))
    [F : Fintype (∀ j, Alphabet U j)]
    (q : (∀ j, Alphabet U j) → ℝ) (hq : q ∈ Posterior.simplex _)
    (emit : ∀ j, Alphabet U j → Space n) (i : V)
    (b : ↥(neighborhood E i) → Bool) (a : ↥(neighborhood E i) → ℝ) :
    ScalarIC.totalCorrelation ((law q).map
      (fun ω (j : ↥(neighborhood E i)) => a j • emit (j.1, b j) (ω (j.1, b j)))) ≤
      ENNReal.ofReal (tcOn (A := Alphabet U) id q (senders E i)) := by
  obtain rfl := Subsingleton.elim F (@Pi.instFintype _ (Alphabet U) (Classical.decEq _) _ _)
  let I := neighborhood E i
  let S := senders E i
  let f : ↥I → ↥S := fun j => ⟨(j.1, b j), Finset.mem_product.mpr ⟨j.2, Finset.mem_univ _⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : ↥S => z.val.1) he)
  let μ := ((law q).map (embed U)).map (restrictWords S)
  have hQ : IsProbabilityMeasure ((law q).map (embed U)) := map_law_probability U hq
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrictWords S).aemeasurable).mpr hQ
  let A : ↥I → Finset (Space n) := fun j => U (f j).val
  let sel : (∀ j, Alphabet U j) → ∀ j, Alphabet A j := fun ω j => ω (f j).val
  let ν := (law q).map sel
  have hsel : Measurable sel := measurable_of_finite _
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hsel.aemeasurable).mpr (law_probability hq)
  let F : ∀ j, Alphabet A j → Space n := fun j t => a j • emit (f j).val t
  have hF : ∀ j, Measurable (F j) := fun _ => measurable_of_finite _
  have hm : μ.map (fun x j => x (f j)) = ν.map (embed A) := by
    have hg : Measurable (fun (x : ↥S → Space n) j => x (f j)) :=
      Measurable.of_eval fun j => measurable_pi_apply (f j)
    unfold μ ν
    rw [Measure.map_map hg (measurable_restrictWords S),
      Measure.map_map (hg.comp (measurable_restrictWords S)) (embed_measurableEmbedding U).measurable,
      Measure.map_map (embed_measurableEmbedding A).measurable hsel]
    rfl
  have htc := select_tc μ f hf
  rw [hm, totalCorrelation_map_embed A ν] at htc
  have ht := (ScalarIC.totalCorrelation_map_words ν hF).trans htc
  unfold ν at ht
  rw [Measure.map_map (ScalarIC.measurable_words hF) hsel] at ht
  rw [← local_totalCorrelation_eq U hq, ENNReal.ofReal_toReal (local_totalCorrelation_ne_top U hq S)]
  exact ht

end

variable {Δ : ℕ} {ε T : ℝ} {l : CoreScore.Links}

/-- One selected sender in each neighboring pair incurs only the total
correlation of the local posterior. -/
theorem local_tc (X : Experiment V n Δ ε l T) (i : V)
    (b : ↥(neighborhood X.E i) → Bool) (a : ↥(neighborhood X.E i) → ℝ) :
    ScalarIC.totalCorrelation ((law X.q).map
      (fun ω (j : ↥(neighborhood X.E i)) => a j • X.emit (j.1, b j) (ω (j.1, b j)))) ≤
      ENNReal.ofReal (X.D i) := by
  exact select_local_tc X.E X.S X.q X.hq X.emit i b a

end Networks.Heat.Split

