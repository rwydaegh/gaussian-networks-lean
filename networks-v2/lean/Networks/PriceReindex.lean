import Networks.AccountingKL
import Networks.CoreKL

/-!
Renaming the users of a scalar channel transports the word law and its
product of marginals together. The dependence coefficient is unchanged.
-/

noncomputable section

namespace Networks.Price

open Letters Letters.Channel MeasureTheory

variable {ι κ : Type} (e : ι ≃ κ) (H : ScalarIC ι)

/-- Use the same bijection on transmitters and receivers. -/
def reindex : ScalarIC κ where
  gain i j := H.gain (e.symm i) (e.symm j)
  power i := H.power (e.symm i)
  power_nonneg i := H.power_nonneg (e.symm i)

@[simp] theorem reindex_gain (i j : κ) :
    (reindex e H).gain i j = H.gain (e.symm i) (e.symm j) := rfl

@[simp] theorem reindex_power (i : κ) :
    (reindex e H).power i = H.power (e.symm i) := rfl

variable [Fintype ι] [Fintype κ] {n : ℕ}

theorem reindex_signal (x : κ → Space n) (i : ι) :
    (reindex e H).signal x (e i) = H.signal (fun j => x (e j)) i := by
  unfold ScalarIC.signal
  rw [← e.sum_comp (fun j => ((reindex e H).gain (e i) j : ℝ) • x j)]
  simp only [reindex_gain, Equiv.symm_apply_apply]

theorem reindex_interference (x : κ → Space n) (i : ι) :
    (reindex e H).interference x (e i) = H.interference (fun j => x (e j)) i := by
  simp only [ScalarIC.interference, reindex_signal, reindex_gain, Equiv.symm_apply_apply]

theorem reindex_score (ν : Measure (κ → Space n)) (i : ι) :
    (reindex e H).score ν (e i) = H.score (ν.map (fun x j => x (e j))) i := by
  let g : (κ → Space n) → ι → Space n := fun x j => x (e j)
  have hg : Measurable g := Measurable.of_eval fun j => measurable_pi_apply (e j)
  have he (f : (ι → Space n) → Space n) (hf : Measurable f) :
      Smoothed.entropy (ν.map g) f = Smoothed.entropy ν (f ∘ g) := by
    unfold Smoothed.entropy
    rw [← GaussianChannel.density_map (ν.map g) hf, Measure.map_map hf hg,
      GaussianChannel.density_map ν (hf.comp hg)]
  change _ = H.score (ν.map g) i
  rw [ScalarIC.score, ScalarIC.score, he _ (H.measurable_signal i),
    he _ (H.measurable_interference i)]
  simp only [reindex_signal, reindex_interference, Function.comp_def, g]

/-- An invertible relabelling preserves the entire total correlation,
including the case of infinite divergence. -/
theorem reindex_totalCorrelation {E : Type} [MeasurableSpace E]
    (ν : Measure (κ → E)) [IsProbabilityMeasure ν] :
    ScalarIC.totalCorrelation (ν.map (fun x i => x (e i))) = ScalarIC.totalCorrelation ν := by
  have hf := Accounting.KL.tc_reindex ν e e.injective
  have hi := Accounting.KL.tc_reindex ν id Function.injective_id
  change ScalarIC.totalCorrelation (ν.map id) = Accounting.KL.tc ν (Set.range id) at hi
  rw [Set.range_id, Measure.map_id] at hi
  rw [e.surjective.range_eq] at hf
  exact hf.trans hi.symm

omit [Fintype ι] [Fintype κ] in
theorem average_of_reindex {ν : Measure (κ → Space n)}
    (hp : (reindex e H).average ν (fun _ => id)) :
    H.average (ν.map (fun x j => x (e j))) (fun _ => id) := by
  let g : (κ → Space n) → ι → Space n := fun x j => x (e j)
  have hg : Measurable g := Measurable.of_eval fun j => measurable_pi_apply (e j)
  intro i
  have hm : Measurable (fun x : ι → Space n => ‖x i‖ ^ 2) :=
    (measurable_pi_apply i).norm.pow_const _
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hg.aemeasurable).mpr (hp (e i)).1, ?_⟩
  change (∫ x, ‖x i‖ ^ 2 ∂ν.map g) ≤ _
  rw [integral_map hg.aemeasurable hm.aestronglyMeasurable]
  have hi := (hp (e i)).2
  rw [reindex_power, Equiv.symm_apply_apply] at hi
  exact hi

variable {H} {C K : ℝ}

/-- The same entropy price holds for the reindexed channel, at all
block lengths and for arbitrary word laws under the energy bounds. -/
theorem entropyPrice_reindex (h : H.EntropyPrice C K) :
    (reindex e H).EntropyPrice C K := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro n hn ν _ hp ht
  let g : (κ → Space n) → ι → Space n := fun x j => x (e j)
  have hg : Measurable g := Measurable.of_eval fun j => measurable_pi_apply (e j)
  have : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have he : ScalarIC.totalCorrelation (ν.map g) = ScalarIC.totalCorrelation ν :=
    reindex_totalCorrelation e ν
  have hb := h.2.2 hn (ν.map g) (average_of_reindex e H hp) (he ▸ ht)
  rw [he] at hb
  rw [← e.sum_comp ((reindex e H).score ν)]
  simp only [reindex_score]
  exact hb

end Networks.Price
