import Networks.HeatReplaceResidual

/-! Conditional Gaussian averaging over a finite label. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {U A E : Type*} [MeasurableSpace U] [MeasurableSpace A] [MeasurableSpace E]
    [MeasurableSingletonClass A]

def labelMass (μ : Measure U) (a : U → A) (i : A) : ℝ :=
  (μ.map a).real {i}

def labelFiber (μ : Measure U) (a : U → A) (i : A) : Measure U :=
  ((μ.map a) {i})⁻¹ • μ.restrict (a ⁻¹' {i})

theorem labelFiber_isProbability (μ : Measure U) [IsFiniteMeasure μ]
    {a : U → A} (ha : Measurable a) {i : A} (hi : 0 < labelMass μ a i) :
    IsProbabilityMeasure (labelFiber μ a i) := by
  have hn : (μ.map a) {i} ≠ 0 := by
    intro hz
    simp [labelMass, Measure.real, hz] at hi
  constructor
  unfold labelFiber
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, ← Measure.map_apply ha (measurableSet_singleton i)]
  exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)

theorem ae_labelFiber (μ : Measure U) {a : U → A} (ha : Measurable a) (i : A) :
    ∀ᵐ w ∂labelFiber μ a i, a w = i := by
  unfold labelFiber
  apply Measure.ae_smul_measure
  exact ae_restrict_mem (ha (measurableSet_singleton i))

/-- A product law of a label and an observation gives the advertised conditional
law at each positive-mass label. -/
theorem measurePreserving_labelFiber
    (μ : Measure U) [IsFiniteMeasure μ] {a : U → A} {x : U → E}
    (ha : Measurable a) (hx : Measurable x) (γ : Measure E) [SFinite γ]
    (hprod : μ.map (fun w => (a w, x w)) = (μ.map a).prod γ)
    {i : A} (hi : 0 < labelMass μ a i) :
    MeasurePreserving x (labelFiber μ a i) γ := by
  refine ⟨hx, ?_⟩
  have hn : (μ.map a) {i} ≠ 0 := by
    intro hz
    simp [labelMass, Measure.real, hz] at hi
  ext s hs
  rw [Measure.map_apply hx hs, labelFiber, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hx hs), Set.inter_comm]
  have hset : a ⁻¹' {i} ∩ x ⁻¹' s = (fun w => (a w, x w)) ⁻¹' ({i} ×ˢ s) := rfl
  rw [hset, ← Measure.map_apply (ha.prodMk hx) ((measurableSet_singleton i).prod hs),
    hprod, Measure.prod_prod, ← mul_assoc, ENNReal.inv_mul_cancel hn (measure_ne_top _ _), one_mul]

theorem labelFiber_smul (μ : Measure U) [IsFiniteMeasure μ]
    {a : U → A} (ha : Measurable a) (i : A) :
    ENNReal.ofReal (labelMass μ a i) • labelFiber μ a i = μ.restrict (a ⁻¹' {i}) := by
  unfold labelMass labelFiber Measure.real
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _), smul_smul]
  by_cases hn : (μ.map a) {i} = 0
  · rw [Measure.map_apply ha (measurableSet_singleton i)] at hn
    rw [Measure.restrict_eq_zero.mpr hn, smul_zero]
  · rw [ENNReal.mul_inv_cancel hn (measure_ne_top _ _), one_smul]

variable [Fintype A]

theorem sum_labelFiber (μ : Measure U) [IsFiniteMeasure μ]
    {a : U → A} (ha : Measurable a) :
    (Measure.sum fun i => ENNReal.ofReal (labelMass μ a i) • labelFiber μ a i) = μ := by
  simp_rw [labelFiber_smul μ ha]
  have hu : (⋃ i : A, a ⁻¹' ({i} : Set A)) = Set.univ := by ext w; simp
  rw [← Measure.restrict_iUnion (fun i j hij => ?_)
    (fun i => ha (measurableSet_singleton i)), hu, Measure.restrict_univ]
  exact (Set.disjoint_singleton.mpr hij).preimage a

/-- Integrate an independent noise extension by conditioning the original law
on its finite label. -/
theorem integral_prod_labelFiber (μ : Measure U) [IsFiniteMeasure μ]
    {a : U → A} (ha : Measurable a) (ν : Measure E) [SFinite ν]
    {f : U × E → ℝ} (hf : Integrable f (μ.prod ν)) :
    (∫ w, f w ∂μ.prod ν) =
      ∑ i, labelMass μ a i * ∫ w, f w ∂(labelFiber μ a i).prod ν := by
  have he : μ.prod ν = Measure.sum (fun i =>
      ENNReal.ofReal (labelMass μ a i) • (labelFiber μ a i).prod ν) := by
    conv_lhs => rw [← sum_labelFiber μ ha, Measure.prod_sum_left]
    simp_rw [Measure.prod_smul_left]
  rw [he] at hf ⊢
  rw [Measure.sum_fintype] at hf ⊢
  rw [integral_finsetSum_measure ((integrable_finsetSum_measure.mp hf))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by exact ENNReal.toReal_nonneg), smul_eq_mul]

omit [MeasurableSingletonClass A] [Fintype A] in
theorem memLp_labelFiber (μ : Measure U) [IsFiniteMeasure μ]
    {a : U → A} {F : Type*} [NormedAddCommGroup F] {f : U → F} {q : ℝ≥0∞}
    (hf : MemLp f q μ) (i : A) (hi : 0 < labelMass μ a i) :
    MemLp f q (labelFiber μ a i) := by
  have hn : (μ.map a) {i} ≠ 0 := by
    intro hz
    simp [labelMass, Measure.real, hz] at hi
  exact (hf.restrict (a ⁻¹' {i})).smul_measure (ENNReal.inv_ne_top.mpr hn)

theorem integrable_prod_labelFiber (μ : Measure U) [IsFiniteMeasure μ]
    {a : U → A} (ha : Measurable a) (ν : Measure E) [SFinite ν]
    {f : U × E → ℝ}
    (hf : ∀ i, 0 < labelMass μ a i → Integrable f ((labelFiber μ a i).prod ν)) :
    Integrable f (μ.prod ν) := by
  have he : μ.prod ν = Measure.sum (fun i =>
      ENNReal.ofReal (labelMass μ a i) • (labelFiber μ a i).prod ν) := by
    conv_lhs => rw [← sum_labelFiber μ ha, Measure.prod_sum_left]
    simp_rw [Measure.prod_smul_left]
  rw [he, Measure.sum_fintype]
  apply integrable_finsetSum_measure.mpr
  intro i _
  by_cases hi : 0 < labelMass μ a i
  · exact (hf i hi).smul_measure ENNReal.ofReal_ne_top
  · have hz : labelMass μ a i = 0 := le_antisymm (le_of_not_gt hi) ENNReal.toReal_nonneg
    simp [hz]

theorem integrable_labelFiber (μ : Measure U) [IsFiniteMeasure μ]
    {a : U → A} (ha : Measurable a) {f : U → ℝ}
    (hf : ∀ i, 0 < labelMass μ a i → Integrable f (labelFiber μ a i)) :
    Integrable f μ := by
  rw [← sum_labelFiber μ ha, Measure.sum_fintype]
  apply integrable_finsetSum_measure.mpr
  intro i _
  by_cases hi : 0 < labelMass μ a i
  · exact (hf i hi).smul_measure ENNReal.ofReal_ne_top
  · have hz : labelMass μ a i = 0 := le_antisymm (le_of_not_gt hi) ENNReal.toReal_nonneg
    simp [hz]

theorem integral_labelFiber (μ : Measure U) [IsFiniteMeasure μ]
    {a : U → A} (ha : Measurable a)
    {f : U → ℝ} (hf : Integrable f μ) :
    (∫ w, f w ∂μ) = ∑ i, labelMass μ a i * ∫ w, f w ∂labelFiber μ a i := by
  rw [← sum_labelFiber μ ha, Measure.sum_fintype] at hf
  conv_lhs => rw [← sum_labelFiber μ ha, Measure.sum_fintype]
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hf)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ labelMass μ a i from ENNReal.toReal_nonneg), smul_eq_mul]

end Networks.HeatReplace
