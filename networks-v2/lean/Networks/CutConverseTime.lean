import Letters.ScoreTest
import Letters.SharedLabels
import Letters.Fano
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-! Disclosing an independent uniform time index averages mutual information. -/

noncomputable section

namespace Networks.CutConverse

open MeasureTheory ProbabilityTheory InformationTheory
open Letters.Fano Letters.ScoreTest
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} [NeZero n]

/-- A singular component at any time has positive weight, so both sides are infinite. -/
private theorem kl_time {X : Type} [MeasurableSpace X]
    (K R : Kernel (Fin n) X) [IsMarkovKernel K] [IsMarkovKernel R] :
    klDiv (uniform (Fin n) ⊗ₘ K) (uniform (Fin n) ⊗ₘ R) =
      (n : ℝ≥0∞)⁻¹ * ∑ t, klDiv (K t) (R t) := by
  by_cases h : ∀ t, K t ≪ R t
  · rw [Letters.SharedLabels.conditional_kl _ _ _ h, uniform, Fintype.card_fin,
      lintegral_smul_measure, smul_eq_mul, lintegral_count, tsum_fintype]
  have ha : ¬ uniform (Fin n) ⊗ₘ K ≪ uniform (Fin n) ⊗ₘ R := by
    intro hac
    have hh := hac.kernel_of_compProd
    rw [uniform, Fintype.card_fin, Measure.ae_ennreal_smul_measure_iff (by simp),
      Measure.ae_count_iff] at hh
    exact h hh
  obtain ⟨t, ht⟩ := not_forall.mp h
  have hs : (∑ i, klDiv (K i) (R i)) = ∞ := by
    apply top_unique
    exact (klDiv_of_not_ac ht).symm.le.trans
      (Finset.single_le_sum (f := fun i => klDiv (K i) (R i))
        (fun _ _ => zero_le) (Finset.mem_univ t))
  rw [klDiv_of_not_ac ha, hs, ENNReal.mul_top (by simp)]

variable {Ω M E : Type} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : Ω → M} {p : Fin n → Ω → E}

/-- The time index is independent of the message and is retained in the observation. -/
theorem info_time (hm : Measurable m) (hp : ∀ t, Measurable (p t)) :
    info ((uniform (Fin n)).prod μ) (fun w => m w.2) (fun w => (w.1, p w.1 w.2)) =
      (n : ℝ≥0∞)⁻¹ * ∑ t, info μ m (p t) := by
  let U := uniform (Fin n)
  let K : Kernel (Fin n) (M × E) :=
    ⟨fun t => μ.map fun ω => (m ω, p t ω), measurable_of_finite _⟩
  let R : Kernel (Fin n) (M × E) :=
    ⟨fun t => (μ.map m).prod (μ.map (p t)), measurable_of_finite _⟩
  let : IsMarkovKernel K :=
    ⟨fun t => (Measure.isProbabilityMeasure_map_iff (hm.prodMk (hp t)).aemeasurable).mpr
      inferInstance⟩
  let : IsProbabilityMeasure (μ.map m) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let : IsMarkovKernel R := by
    refine ⟨fun t => ?_⟩
    let : IsProbabilityMeasure (μ.map (p t)) :=
      (Measure.isProbabilityMeasure_map_iff (hp t).aemeasurable).mpr inferInstance
    change IsProbabilityMeasure ((μ.map m).prod (μ.map (p t)))
    infer_instance
  let g (w : Fin n × M × E) := (w.2.1, w.1, w.2.2)
  let f (w : M × Fin n × E) := (w.2.1, w.1, w.2.2)
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hv : Measurable (fun w : Fin n × Ω => (w.1, p w.1 w.2)) :=
    measurable_fst.prodMk (measurable_from_prod_countable_right hp)
  have hj : (U.prod μ).map (fun w => (m w.2, w.1, p w.1 w.2)) = (U ⊗ₘ K).map g := by
    ext s hs
    have hm' : Measurable (fun w : Fin n × Ω => (m w.2, w.1, p w.1 w.2)) :=
      (hm.comp measurable_snd).prodMk hv
    rw [Measure.map_apply hm' hs, Measure.prod_apply (hs.preimage hm'),
      Measure.map_apply hg hs, Measure.compProd_apply (hs.preimage hg)]
    apply lintegral_congr_ae
    filter_upwards with t
    change _ = (μ.map fun ω => (m ω, p t ω)) (Prod.mk t ⁻¹' g ⁻¹' s)
    rw [Measure.map_apply (hm.prodMk (hp t)) ((hs.preimage hg).preimage measurable_prodMk_left)]
    rfl
  have hr : ((U.prod μ).map (fun w => m w.2)).prod
      ((U.prod μ).map (fun w => (w.1, p w.1 w.2))) = (U ⊗ₘ R).map g := by
    have hfirst : (U.prod μ).map (fun w => m w.2) = μ.map m := by
      change (U.prod μ).map (m ∘ Prod.snd) = _
      rw [← Measure.map_map hm measurable_snd, ← Measure.snd, Measure.snd_prod]
    rw [hfirst]
    refine Measure.prod_eq fun s a hs ha => ?_
    rw [Measure.map_apply hg (hs.prod ha),
      Measure.compProd_apply ((hs.prod ha).preimage hg), Measure.map_apply hv ha,
      Measure.prod_apply (ha.preimage hv), ← lintegral_const_mul _ (measurable_of_finite _)]
    apply lintegral_congr_ae
    filter_upwards with t
    change (μ.map m).prod (μ.map (p t)) (s ×ˢ (Prod.mk t ⁻¹' a)) = _
    rw [Measure.prod_prod, Measure.map_apply (hp t) (ha.preimage measurable_prodMk_left)]
    rfl
  unfold info
  rw [hj, hr]
  refine Eq.trans ?_ (kl_time K R)
  refine le_antisymm (klDiv_map_le _ _ hg) ?_
  have h := klDiv_map_le ((U ⊗ₘ K).map g) ((U ⊗ₘ R).map g) hf
  rwa [Measure.map_map hf hg, Measure.map_map hf hg,
    show f ∘ g = id by rfl, Measure.map_id, Measure.map_id] at h

end Networks.CutConverse
