import Networks.LupinMixture
import Networks.LupinPosterior
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Finite word alphabets, their probability vectors, and their total correlation. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal BigOperators Classical

namespace Networks.LupinDiscrete

section FiniteLaw

variable {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The probability mass of an atom, in real units. -/
def mass (μ : Measure α) (x : α) : ℝ := μ.real {x}

/-- A measure with the prescribed nonnegative masses. -/
def law (p : α → ℝ) : Measure α :=
  Measure.sum fun x => ENNReal.ofReal (p x) • Measure.dirac x

private theorem sum_mass_set (μ : Measure α) [IsFiniteMeasure μ] (s : Set α)
    (hs : MeasurableSet s) : (∑ x, if x ∈ s then mass μ x else 0) = μ.real s := by
  have h := μ.tsum_indicator_apply_singleton s hs
  rw [tsum_fintype] at h
  have hf (x : α) (_ : x ∈ Finset.univ) : s.indicator (fun x => μ {x}) x ≠ ∞ := by
    by_cases hx : x ∈ s <;> simp [hx, measure_ne_top]
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum hf] at hr
  simpa [Set.indicator_apply, apply_ite, mass, measureReal_def] using hr

theorem mass_mem_simplex (μ : Measure α) [IsProbabilityMeasure μ] :
    mass μ ∈ Posterior.simplex α := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  simpa [measureReal_def] using sum_mass_set μ univ MeasurableSet.univ

theorem law_mass (μ : Measure α) [IsFiniteMeasure μ] : law (mass μ) = μ := by
  simpa [law, mass, measureReal_def, ENNReal.ofReal_toReal, measure_ne_top] using
    (Measure.sum_smul_dirac μ)

omit [Fintype α] in
theorem law_apply_singleton (p : α → ℝ) (x : α) : law p {x} = ENNReal.ofReal (p x) := by
  rw [law, Measure.sum_smul_dirac_singleton]

omit [Fintype α] in
theorem mass_law {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) : mass (law p) = p := by
  funext x
  simp [mass, measureReal_def, law_apply_singleton, ENNReal.toReal_ofReal (hp x)]

omit [MeasurableSingletonClass α] in
theorem law_probability {p : α → ℝ} (hp : p ∈ Posterior.simplex α) :
    IsProbabilityMeasure (law p) := by
  constructor
  simp only [law, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp.1 x), hp.2, ENNReal.ofReal_one]

theorem mass_map (μ : Measure α) [IsFiniteMeasure μ] {g : α → β} (hg : Measurable g) :
    mass (μ.map g) = Posterior.marginal g (mass μ) := by
  funext y
  unfold mass Posterior.marginal
  simp only [measureReal_def, Measure.map_apply hg (measurableSet_singleton y)]
  simpa [mass, measureReal_def] using
    (sum_mass_set μ (g ⁻¹' {y}) (hg (measurableSet_singleton y))).symm

private theorem finite_integrable (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Integrable f μ := by
  rw [← Measure.sum_smul_dirac μ]
  exact integrable_sum_dirac (fun _ => measure_ne_top _ _) (hasSum_fintype _).summable

/-- Absolute continuity on a finite alphabet can be checked atom by atom. -/
private theorem absolutelyContinuous_of_atoms {μ ν : Measure α}
    (h : ∀ x, ν {x} = 0 → μ {x} = 0) : μ ≪ ν := by
  intro s hs
  have hm := μ.tsum_indicator_apply_singleton s (Set.to_countable s).measurableSet
  rw [← hm, tsum_eq_zero_iff]
  intro x
  by_cases hx : x ∈ s
  · have hsub : ({x} : Set α) ⊆ s := singleton_subset_iff.mpr hx
    simp [hx, h x (le_zero_iff.mp ((measure_mono hsub).trans_eq hs))]
  · simp [hx]

/-- On a nonzero reference atom the likelihood ratio is the ratio of the two masses. -/
private theorem llr_eq_log_div {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) (x : α) (hv : ν {x} ≠ 0) :
    llr μ ν x = Real.log (mass μ x / mass ν x) := by
  have hr := Measure.setLIntegral_rnDeriv' h (measurableSet_singleton x)
  rw [lintegral_singleton] at hr
  have hp : ((μ.rnDeriv ν x) * ν {x}).toReal = (μ {x}).toReal :=
    congrArg ENNReal.toReal hr
  rw [ENNReal.toReal_mul] at hp
  have hn : mass ν x ≠ 0 := by
    simp [mass, measureReal_def, ENNReal.toReal_eq_zero_iff, hv, measure_ne_top]
  unfold llr
  congr 1
  exact (eq_div_iff hn).2 hp

/-- Relative entropy on a finite alphabet is the expected log atom ratio. -/
theorem toReal_klDiv_eq_sum (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : μ ≪ ν) :
    (klDiv μ ν).toReal = ∑ x, mass μ x * Real.log (mass μ x / mass ν x) := by
  rw [toReal_klDiv_of_measure_eq h (by simp), integral_fintype (finite_integrable μ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hv : ν {x} = 0
  · simp [mass, measureReal_def, h hv]
  · rw [llr_eq_log_div h x hv]
    rfl

/-- Expectations respect finite marginalization. -/
theorem sum_mass_map_mul [Fintype β] (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → β} (hg : Measurable g) (f : β → ℝ) :
    (∑ y, mass (μ.map g) y * f y) = ∑ x, mass μ x * f (g x) := by
  let : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have h := integral_map (μ := μ) hg.aemeasurable
    (measurable_of_countable f).aestronglyMeasurable
  rw [integral_fintype (finite_integrable (μ.map g) f),
    integral_fintype (finite_integrable μ (fun x => f (g x)))] at h
  exact h

end FiniteLaw

section TotalCorrelation

variable {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (μ : Measure (∀ i, A i)) [IsProbabilityMeasure μ]

omit [Fintype ι] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private theorem eval_probability (i : ι) : IsProbabilityMeasure (μ.map (Function.eval i)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance

omit [Fintype ι] [∀ i, Fintype (A i)] [IsProbabilityMeasure μ] in
private theorem atom_le_marginal (x : ∀ i, A i) (i : ι) :
    μ {x} ≤ μ.map (Function.eval i) {x i} := by
  rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)]
  exact measure_mono (singleton_subset_iff.mpr rfl)

private theorem joint_ac_product : μ ≪ Measure.pi (fun i => μ.map (Function.eval i)) := by
  let := eval_probability μ
  apply absolutelyContinuous_of_atoms
  intro x h
  rw [Measure.pi_singleton, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  exact le_zero_iff.mp ((atom_le_marginal μ x i).trans_eq hi)

/-- Total correlation is finite on a finite product alphabet. -/
theorem totalCorrelation_ne_top : ScalarIC.totalCorrelation μ ≠ ∞ := by
  let := eval_probability μ
  exact klDiv_ne_top (joint_ac_product μ) (finite_integrable μ _)

/-- Total correlation in nats is the sum of marginal Shannon entropies minus joint entropy. -/
theorem totalCorrelation_eq : (ScalarIC.totalCorrelation μ).toReal =
    (∑ i, Posterior.entropy (Posterior.marginal (Function.eval i) (mass μ))) -
      Posterior.entropy (mass μ) := by
  let := eval_probability μ
  let ν := Measure.pi fun i => μ.map (Function.eval i)
  change (klDiv μ ν).toReal = _
  rw [toReal_klDiv_eq_sum μ ν (joint_ac_product μ)]
  have hprod (x : ∀ i, A i) : mass ν x = ∏ i, mass (μ.map (Function.eval i)) (x i) := by
    simp [ν, mass, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hx (x : ∀ i, A i) : mass μ x * Real.log (mass μ x / mass ν x) =
      mass μ x * Real.log (mass μ x) -
        ∑ i, mass μ x * Real.log (mass (μ.map (Function.eval i)) (x i)) := by
    by_cases hz : μ {x} = 0
    · simp [mass, measureReal_def, hz]
    have hp : mass μ x ≠ 0 := by
      simp [mass, measureReal_def, ENNReal.toReal_eq_zero_iff, hz, measure_ne_top]
    have hm (i : ι) : mass (μ.map (Function.eval i)) (x i) ≠ 0 := by
      have ht : (μ.map (Function.eval i)) {x i} ≠ 0 :=
        fun h => hz (le_zero_iff.mp ((atom_le_marginal μ x i).trans_eq h))
      simp [mass, measureReal_def, ENNReal.toReal_eq_zero_iff, ht, measure_ne_top]
    rw [hprod, Real.log_div hp (Finset.prod_ne_zero_iff.mpr fun i _ => hm i),
      Real.log_prod (fun i _ => hm i), mul_sub, Finset.mul_sum]
  simp_rw [hx]
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hm (i : ι) :
      (∑ x, mass μ x * Real.log (mass (μ.map (Function.eval i)) (x i))) =
        -Posterior.entropy (Posterior.marginal (Function.eval i) (mass μ)) := by
    rw [← sum_mass_map_mul μ (measurable_pi_apply i)
      (fun y => Real.log (mass (μ.map (Function.eval i)) y)),
      ← mass_map μ (measurable_pi_apply i)]
    simp [Posterior.entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  simp_rw [hm, Posterior.entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

end TotalCorrelation

section Mixture

variable {α β κ : Type*} [Fintype α] [Fintype κ] [MeasurableSpace α]
  [MeasurableSingletonClass α] [MeasurableSpace β]

/-- The measure attached to the weighted probability vector is the mixture of class laws. -/
theorem law_mix (w : κ → ℝ) (p : κ → α → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hp : ∀ k, p k ∈ Posterior.simplex α) :
    law (fun x => ∑ k, w k * p k x) = LupinMixture.mix w (fun k => law (p k)) := by
  apply Measure.ext_of_singleton
  intro x
  rw [law_apply_singleton, LupinMixture.mix_apply,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hw k) ((hp k).1 x))]
  simp_rw [law_apply_singleton, ENNReal.ofReal_mul (hw _)]

omit [Fintype α] [MeasurableSingletonClass α] in
/-- The mixture can be transported by a measurable map. -/
theorem map_mix (w : κ → ℝ) (P : κ → Measure α) {f : α → β} (hf : Measurable f) :
    (LupinMixture.mix w P).map f = LupinMixture.mix w (fun k => (P k).map f) := by
  ext s hs
  rw [Measure.map_apply hf hs, LupinMixture.mix_apply, LupinMixture.mix_apply]
  simp_rw [Measure.map_apply hf hs]

/-- An injective measurable label change preserves relative entropy. -/
theorem klDiv_map_embedding {γ : Type*} [MeasurableSpace γ] {f : γ → β}
    (hf : MeasurableEmbedding f) (μ ν : Measure γ) [IsProbabilityMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν hf.measurable) ?_
  obtain ⟨x, -⟩ := (Filter.Eventually.of_forall (fun _ : γ => True.intro) : ∀ᵐ _ ∂μ, True).exists
  let : Nonempty γ := ⟨x⟩
  have h := klDiv_map_le (μ.map f) (ν.map f) hf.measurable_invFun
  rw [Measure.map_map hf.measurable_invFun hf.measurable,
    Measure.map_map hf.measurable_invFun hf.measurable, hf.leftInverse_invFun.id,
    Measure.map_id, Measure.map_id] at h
  exact h

omit [Fintype α] [MeasurableSingletonClass α] in
/-- Class information is unchanged by an injective measurable label change. -/
theorem information_map_embedding (w : κ → ℝ) (P : κ → Measure α)
    [∀ k, IsProbabilityMeasure (P k)] [IsFiniteMeasure (LupinMixture.mix w P)]
    {f : α → β} (hf : MeasurableEmbedding f) :
    LupinMixture.information w (fun k => (P k).map f) = LupinMixture.information w P := by
  unfold LupinMixture.information
  simp_rw [← map_mix w P hf.measurable, klDiv_map_embedding hf]

/-- The expected divergence of the class laws to the mixture is the Shannon entropy drop. -/
theorem information_law_mix (w : κ → ℝ) (p : κ → α → ℝ) (hw : ∀ k, 0 < w k)
    (hs : ∑ k, w k = 1) (hp : ∀ k, p k ∈ Posterior.simplex α) :
    LupinMixture.information w (fun k => law (p k)) =
      Posterior.entropy (fun x => ∑ k, w k * p k x) - ∑ k, w k * Posterior.entropy (p k) := by
  let q : α → ℝ := fun x => ∑ k, w k * p k x
  let P (k : κ) := law (p k)
  let μ := LupinMixture.mix w P
  let (k : κ) : IsProbabilityMeasure (P k) := law_probability (hp k)
  let : IsProbabilityMeasure μ := LupinMixture.probability_mix w P (fun k => (hw k).le) hs
  have hμ : law q = μ := law_mix w p (fun k => (hw k).le) hp
  have hq (x : α) : 0 ≤ q x := Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le ((hp k).1 x)
  have hmq : mass μ = q := by rw [← hμ, mass_law hq]
  have hle (x : α) (k : κ) : w k * p k x ≤ q x :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le ((hp j).1 x)) (Finset.mem_univ _)
  have hqpos (k : κ) (x : α) (hx : 0 < p k x) : 0 < q x :=
    (mul_pos (hw k) hx).trans_le (hle x k)
  have hac (k : κ) : P k ≪ μ := by
    apply absolutelyContinuous_of_atoms
    intro x h
    have hz : q x = 0 := by rw [← hmq, mass, measureReal_def, h, ENNReal.toReal_zero]
    have hpz : p k x = 0 := by
      by_contra hpz
      exact (hqpos k x (lt_of_le_of_ne ((hp k).1 x) (Ne.symm hpz))).ne' hz
    simp [P, law_apply_singleton, hpz]
  have hk (k : κ) : (klDiv (P k) μ).toReal =
      -Posterior.entropy (p k) - ∑ x, p k x * Real.log (q x) := by
    rw [toReal_klDiv_eq_sum _ _ (hac k), hmq, show mass (P k) = p k from mass_law (hp k).1]
    have ht (x : α) : p k x * Real.log (p k x / q x) =
        p k x * Real.log (p k x) - p k x * Real.log (q x) := by
      by_cases hz : p k x = 0
      · simp [hz]
      have hpos := lt_of_le_of_ne ((hp k).1 x) (Ne.symm hz)
      rw [Real.log_div hz (hqpos k x hpos).ne', mul_sub]
    simp_rw [ht, Finset.sum_sub_distrib, Posterior.entropy, Real.negMulLog, neg_mul,
      Finset.sum_neg_distrib, neg_neg]
  change (∑ k, w k * (klDiv (P k) μ).toReal) = _
  have hcross : (∑ k, w k * ∑ x, p k x * Real.log (q x)) = -Posterior.entropy q := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    simp only [q, Posterior.entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
  simp_rw [hk, mul_sub, Finset.sum_sub_distrib, hcross, mul_neg, Finset.sum_neg_distrib]
  change -(∑ k, w k * Posterior.entropy (p k)) - -Posterior.entropy q = _
  ring

end Mixture

section FiniteSupport

variable {ι : Type} [Fintype ι] {A E : ι → Type}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, MeasurableSingletonClass (E i)]

/-- The probability experiment on finite words may label each coordinate injectively. -/
theorem totalCorrelation_map_injective (ρ : Measure (∀ i, A i)) [IsProbabilityMeasure ρ]
    (e : ∀ i, A i → E i) (he : ∀ i, Function.Injective (e i)) :
    ScalarIC.totalCorrelation (ρ.map (fun x i => e i (x i))) =
      ScalarIC.totalCorrelation ρ := by
  let f : (∀ i, A i) → (∀ i, E i) := fun x i => e i (x i)
  have hf : MeasurableEmbedding f := by
    refine ⟨fun x y h => funext fun i => he i (congrFun h i), measurable_of_countable f, ?_⟩
    intro s _
    exact ((Set.toFinite s).image f).measurableSet
  let : IsProbabilityMeasure (ρ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance
  let := eval_probability ρ
  let := eval_probability (ρ.map f)
  let ν := Measure.pi fun i => ρ.map (Function.eval i)
  have hp : ν.map f = Measure.pi (fun i => (ρ.map f).map (Function.eval i)) := by
    refine (measurePreserving_pi _ _ (f := e) fun i => ?_).map_eq
    refine ⟨measurable_of_countable _, ?_⟩
    rw [Measure.map_map (measurable_of_countable (e i)) (measurable_pi_apply i),
      Measure.map_map (measurable_pi_apply i) hf.measurable]
    rfl
  change klDiv (ρ.map f) (Measure.pi _) = klDiv ρ ν
  rw [← hp]
  exact klDiv_map_embedding hf ρ ν

variable (S : ∀ i, Finset (E i))

/-- The finite alphabet of possible words at a coordinate. -/
abbrev Alphabet (i : ι) := {w : E i // w ∈ S i}

/-- Recover the words by forgetting membership in each finite alphabet. -/
def embed (x : ∀ i, Alphabet S i) : ∀ i, E i := fun i => (x i).val

theorem embed_measurableEmbedding : MeasurableEmbedding (embed S) := by
  refine ⟨fun x y h => funext fun i => Subtype.ext (congrFun h i),
    measurable_of_countable _, ?_⟩
  intro s _
  exact ((Set.toFinite s).image (embed S)).measurableSet

theorem totalCorrelation_map_embed (ρ : Measure (∀ i, Alphabet S i)) [IsProbabilityMeasure ρ] :
    ScalarIC.totalCorrelation (ρ.map (embed S)) = ScalarIC.totalCorrelation ρ :=
  totalCorrelation_map_injective ρ (fun _ => Subtype.val) (fun _ => Subtype.val_injective)

theorem map_law_probability {p : (∀ i, Alphabet S i) → ℝ}
    (hp : p ∈ Posterior.simplex (∀ i, Alphabet S i)) :
    IsProbabilityMeasure ((law p).map (embed S)) :=
  (Measure.isProbabilityMeasure_map_iff
    (embed_measurableEmbedding S).measurable.aemeasurable).2 (law_probability hp)

theorem totalCorrelation_map_law_eq {p : (∀ i, Alphabet S i) → ℝ}
    (hp : p ∈ Posterior.simplex (∀ i, Alphabet S i)) :
    (ScalarIC.totalCorrelation ((law p).map (embed S))).toReal =
      (∑ i, Posterior.entropy (Posterior.marginal (Function.eval i) p)) - Posterior.entropy p := by
  let := law_probability hp
  rw [totalCorrelation_map_embed, totalCorrelation_eq, mass_law hp.1]

theorem totalCorrelation_map_law_ne_top {p : (∀ i, Alphabet S i) → ℝ}
    (hp : p ∈ Posterior.simplex (∀ i, Alphabet S i)) :
    ScalarIC.totalCorrelation ((law p).map (embed S)) ≠ ∞ := by
  let := law_probability hp
  rw [totalCorrelation_map_embed]
  exact totalCorrelation_ne_top _

/-- A probability law carried by a finite set of word tuples lifts to a probability vector
on the product of its finite coordinate alphabets. -/
theorem exists_finite_alphabet (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (hμ : ∃ T : Set (∀ i, E i), T.Finite ∧ ∀ᵐ x ∂μ, x ∈ T) :
    ∃ (S : ∀ i, Finset (E i)) (p : (∀ i, Alphabet S i) → ℝ),
      p ∈ Posterior.simplex (∀ i, Alphabet S i) ∧ (law p).map (embed S) = μ := by
  obtain ⟨T, hT, h⟩ := hμ
  let S (i : ι) := (hT.image (Function.eval i)).toFinset
  let ρ := μ.comap (embed S)
  have hm : ρ.map (embed S) = μ := by
    rw [(embed_measurableEmbedding S).map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (h.mono fun x hx =>
      ⟨fun i => ⟨x i, (hT.image (Function.eval i)).mem_toFinset.mpr ⟨x, hx, rfl⟩⟩, rfl⟩)
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (embed_measurableEmbedding S).measurable.aemeasurable).1
      (hm ▸ inferInstance)
  exact ⟨S, mass ρ, mass_mem_simplex ρ, by rw [law_mass, hm]⟩

/-- A finitely supported word law has finite total correlation. -/
theorem totalCorrelation_ne_top_of_finite_support (μ : Measure (∀ i, E i))
    [IsProbabilityMeasure μ] (hμ : ∃ T : Set (∀ i, E i), T.Finite ∧ ∀ᵐ x ∂μ, x ∈ T) :
    ScalarIC.totalCorrelation μ ≠ ∞ := by
  obtain ⟨S, p, hp, rfl⟩ := exists_finite_alphabet μ hμ
  exact totalCorrelation_map_law_ne_top S hp

/-- The probability-vector and ambient word-law mixtures agree. -/
theorem mix_map_law {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (p : κ → (∀ i, Alphabet S i) → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hp : ∀ k, p k ∈ Posterior.simplex (∀ i, Alphabet S i)) :
    LupinMixture.mix w (fun k => (law (p k)).map (embed S)) =
      (law (fun x => ∑ k, w k * p k x)).map (embed S) := by
  rw [← map_mix w (fun k => law (p k)) (embed_measurableEmbedding S).measurable,
    ← law_mix w p hw hp]

/-- The ambient class information equals the discrete Shannon entropy drop. -/
theorem information_map_law_mix {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (p : κ → (∀ i, Alphabet S i) → ℝ) (hw : ∀ k, 0 < w k) (hs : ∑ k, w k = 1)
    (hp : ∀ k, p k ∈ Posterior.simplex (∀ i, Alphabet S i)) :
    LupinMixture.information w (fun k => (law (p k)).map (embed S)) =
      Posterior.entropy (fun x => ∑ k, w k * p k x) - ∑ k, w k * Posterior.entropy (p k) := by
  let (k : κ) := law_probability (hp k)
  let := LupinMixture.probability_mix w (fun k => law (p k)) (fun k => (hw k).le) hs
  rw [information_map_embedding w (fun k => law (p k)) (embed_measurableEmbedding S)]
  exact information_law_mix w p hw hs hp

/-- Real observables of a finite word law are integrable. -/
theorem integrable_map_embed (ρ : Measure (∀ i, Alphabet S i)) [IsFiniteMeasure ρ]
    (f : (∀ i, E i) → ℝ) : Integrable f (ρ.map (embed S)) :=
  ((embed_measurableEmbedding S).integrable_map_iff).2 (finite_integrable ρ (f ∘ embed S))

/-- The image of a law on the product alphabet is carried by a finite set. -/
theorem map_embed_finite_support (ρ : Measure (∀ i, Alphabet S i)) :
    ∃ T : Set (∀ i, E i), T.Finite ∧ ∀ᵐ x ∂ρ.map (embed S), x ∈ T := by
  refine ⟨Set.range (embed S), Set.finite_range _, ?_⟩
  exact (embed_measurableEmbedding S).ae_map_iff.2 (ae_of_all _ Set.mem_range_self)

/-- Lupin's finite transcript for an ambient finite-support word law. Its classes use
one common product alphabet and have the stated information and total-correlation budgets. -/
theorem exists_word_posterior_decomposition (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (hμ : ∃ T : Set (∀ i, E i), T.Finite ∧ ∀ᵐ x ∂μ, x ∈ T) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (S : ∀ i, Finset (E i)) (κ : Type) (_ : Fintype κ) (w : κ → ℝ)
      (q : κ → (∀ i, Alphabet S i) → ℝ),
      (∀ k, 0 < w k) ∧ w ∈ Posterior.simplex κ ∧
      (∀ k, q k ∈ Posterior.simplex (∀ i, Alphabet S i)) ∧
      (∀ k, LupinPosterior.smallCorrelation (Alphabet S) σ (q k)) ∧
      LupinMixture.mix w (fun k => (law (q k)).map (embed S)) = μ ∧
      LupinMixture.information w (fun k => (law (q k)).map (embed S)) ≤
        (Fintype.card ι : ℝ) * (ScalarIC.totalCorrelation μ).toReal / σ ^ 2 ∧
      (∑ k, w k * (ScalarIC.totalCorrelation ((law (q k)).map (embed S))).toReal) ≤
        (Fintype.card ι : ℝ) * (ScalarIC.totalCorrelation μ).toReal := by
  obtain ⟨S, p, hp, hm⟩ := exists_finite_alphabet μ hμ
  obtain ⟨κ, _, w, q, hwpos, hw, hq, he, hc, hi, ht⟩ :=
    LupinPosterior.exists_posterior_decomposition (Alphabet S) hσ hp
  have hqsum : (fun x => ∑ k, w k * q k x) = p := by
    funext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he x
  have hpTC : (ScalarIC.totalCorrelation μ).toReal = LupinPosterior.totalCorrelation (Alphabet S) p := by
    rw [← hm, totalCorrelation_map_law_eq S hp]
    rfl
  refine ⟨S, κ, ‹Fintype κ›, w, q, hwpos, hw, hq, hc, ?_, ?_, ?_⟩
  · rw [mix_map_law S w q hw.1 hq, hqsum, hm]
  · rw [information_map_law_mix S w q hwpos hw.2 hq, hqsum, hpTC]
    exact hi
  · simp_rw [totalCorrelation_map_law_eq S (hq _), hpTC]
    exact ht

end FiniteSupport

end Networks.LupinDiscrete
