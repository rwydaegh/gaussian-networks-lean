import Networks.Posterior
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod

/-! Lift a coupling of a finite mixture to couplings of its components. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal

namespace Networks.Heat

private theorem map_withDensity_comp {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) {f : E → F} (hf : Measurable f) {g : F → ℝ≥0∞}
    (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

private theorem withDensity_fintype_sum {Ω E : Type*} [Fintype Ω] [MeasurableSpace E]
    (μ : Measure E) {q : Ω → E → ℝ≥0∞} (hq : ∀ a, Measurable (q a)) :
    μ.withDensity (fun x => ∑ a, q a x) = ∑ a, μ.withDensity (q a) := by
  rw [← Measure.sum_fintype, ← withDensity_tsum hq]
  congr 1
  funext x
  rw [tsum_fintype]
  simp only [Finset.sum_apply]

/-- Split a coupling according to the mixture on its first marginal. Component
probabilities of mass zero are assigned the independent coupling. -/
theorem exists_couplings_of_mixture {Ω E F : Type*} [Fintype Ω] [MeasurableSpace E]
    [MeasurableSpace F] (p : Ω → ℝ) (ν : Ω → Measure E) (ρ : Measure F)
    [∀ a, IsProbabilityMeasure (ν a)] [IsProbabilityMeasure ρ]
    (π : Measure (E × F)) [IsProbabilityMeasure π]
    (hfst : π.map Prod.fst = ∑ a, ENNReal.ofReal (p a) • ν a) :
    ∃ κ : Ω → Measure (E × F), (∀ a, IsProbabilityMeasure (κ a)) ∧
      (∀ a, (κ a).map Prod.fst = ν a) ∧
      (∑ a, ENNReal.ofReal (p a) • κ a) = π ∧
      (∀ a, ENNReal.ofReal (p a) = 0 → κ a = (ν a).prod ρ) := by
  classical
  let ν₀ := π.map Prod.fst
  let m := fun a => ENNReal.ofReal (p a) • ν a
  let f := fun a => (m a).rnDeriv ν₀
  let η := fun a => π.withDensity (f a ∘ Prod.fst)
  have hf (a : Ω) : Measurable (f a) := Measure.measurable_rnDeriv _ _
  have hm (a : Ω) : m a ≤ ν₀ := by
    change m a ≤ π.map Prod.fst
    rw [hfst, ← Measure.sum_fintype]
    exact Measure.le_sum m a
  have hν (a : Ω) : ν₀.withDensity (f a) = m a := by
    let : IsFiniteMeasure (m a) := (ν a).smul_finite ENNReal.ofReal_ne_top
    exact Measure.withDensity_rnDeriv_eq _ _ (hm a).absolutelyContinuous
  have hη (a : Ω) : (η a).map Prod.fst = m a :=
    (map_withDensity_comp π measurable_fst (hf a)).trans (hν a)
  have hsum : (fun x => ∑ a, f a x) =ᵐ[ν₀] (fun _ => 1) := by
    have he : ν₀.withDensity (fun x => ∑ a, f a x) = ν₀ := by
      rw [withDensity_fintype_sum ν₀ hf]
      simp_rw [hν]
      exact hfst.symm
    have h := Measure.rnDeriv_withDensity ν₀ (Finset.measurable_sum (Finset.univ : Finset Ω) fun a _ => hf a)
    rw [he] at h
    exact h.symm.trans (Measure.rnDeriv_self ν₀)
  have hπ : ∑ a, η a = π := by
    rw [← withDensity_fintype_sum π (fun a => (hf a).comp measurable_fst)]
    have he : (fun xy : E × F => ∑ a, f a xy.1) =ᵐ[π] (fun _ => 1) :=
      ae_of_ae_map measurable_fst.aemeasurable hsum
    exact (withDensity_congr_ae he).trans withDensity_one
  let κ := fun a => if ENNReal.ofReal (p a) = 0 then (ν a).prod ρ
    else (ENNReal.ofReal (p a))⁻¹ • η a
  have hκ (a : Ω) : (κ a).map Prod.fst = ν a := by
    by_cases ha : ENNReal.ofReal (p a) = 0
    · simp only [κ, ite_eq_left ha, Measure.map_fst_prod, measure_univ, one_smul]
    · simp only [κ, ite_eq_right ha, Measure.map_smul _ measurable_fst.aemeasurable, hη]
      change (ENNReal.ofReal (p a))⁻¹ • (ENNReal.ofReal (p a) • ν a) = ν a
      rw [smul_smul, ENNReal.inv_mul_cancel ha ENNReal.ofReal_ne_top, one_smul]
  refine ⟨κ, fun a => ?_, hκ, ?_, fun a ha => by simp only [κ, ite_eq_left ha]⟩
  · exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hκ a ▸ inferInstance)
  · rw [← hπ]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : ENNReal.ofReal (p a) = 0
    · have hzero : (η a).map Prod.fst = 0 := by simp [hη, m, ha]
      rw [Measure.map_eq_zero_iff measurable_fst.aemeasurable] at hzero
      simp [ha, hzero]
    · simp only [κ, ite_eq_right ha, smul_smul, ENNReal.mul_inv_cancel ha ENNReal.ofReal_ne_top, one_smul]

/-- Integrating against the mixture equals the average of the component integrals. -/
theorem integral_fintype_mixture {Ω E F : Type*} [Fintype Ω] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a)
    {ν : Ω → Measure E} {f : E → F}
    (hf : Integrable f (∑ a, ENNReal.ofReal (p a) • ν a)) :
    ∫ x, f x ∂(∑ a, ENNReal.ofReal (p a) • ν a) = ∑ a, p a • ∫ x, f x ∂ν a := by
  rw [← Measure.sum_fintype] at hf ⊢
  rw [integral_sum_measure hf, tsum_fintype]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (hp _)]

private theorem integrable_of_mixture {Ω E F : Type*} [Fintype Ω] [MeasurableSpace E]
    [NormedAddCommGroup F] {p : Ω → ℝ} {ν : Ω → Measure E} {f : E → F}
    (hf : Integrable f (∑ a, ENNReal.ofReal (p a) • ν a)) {a : Ω}
    (ha : ENNReal.ofReal (p a) ≠ 0) : Integrable f (ν a) := by
  rw [← Measure.sum_fintype] at hf
  exact (integrable_smul_measure ha ENNReal.ofReal_ne_top).mp
    (hf.mono_measure (Measure.le_sum (fun a => ENNReal.ofReal (p a) • ν a) a))

private theorem norm_integral_sq_le {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → F} (hf : Integrable f μ) (hs : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    _ ≤ (∫ x, ‖f x‖ ∂μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _
    _ ≤ _ := (convexOn_pow 2).map_integral_le ((continuous_pow 2).continuousOn)
      isClosed_Ici (ae_of_all _ fun _ => norm_nonneg _) hf.norm hs

/-- The conditional component means inherit the coupling cost by Jensen's
inequality. `r` is the mean displacement, and `κ` gives the second marginal
in each component. -/
theorem exists_componentMeans_of_mixture {Ω E : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (ν : Ω → Measure E) (ρ : Measure E)
    [∀ a, IsProbabilityMeasure (ν a)] [IsProbabilityMeasure ρ]
    (π : Measure (E × E)) [IsProbabilityMeasure π]
    (hfst : π.map Prod.fst = ∑ a, ENNReal.ofReal (p a) • ν a)
    (hsnd : π.map Prod.snd = ρ)
    (hν : ∀ a, Integrable id (ν a)) (hρ : Integrable id ρ)
    (hcost : Integrable (fun xy : E × E => ‖xy.1 - xy.2‖ ^ 2) π) :
    ∃ (κ : Ω → Measure E) (r : Ω → E), (∀ a, IsProbabilityMeasure (κ a)) ∧
      (∀ a, Integrable id (κ a)) ∧
      (∑ a, ENNReal.ofReal (p a) • κ a) = ρ ∧
      (∀ a, r a + (∫ z, z ∂κ a) = ∫ y, y ∂ν a) ∧
      (∑ a, p a • (∫ z, z ∂κ a)) = ∫ z, z ∂ρ ∧
      (∑ a, p a * ‖r a‖ ^ 2) ≤ ∫ xy : E × E, ‖xy.1 - xy.2‖ ^ 2 ∂π := by
  classical
  obtain ⟨η, hηprob, hηfst, hηmix, hηzero⟩ := exists_couplings_of_mixture p ν ρ π hfst
  let κ := fun a => (η a).map Prod.snd
  let r := fun a => ∫ xy : E × E, xy.1 - xy.2 ∂η a
  have hκmix : (∑ a, ENNReal.ofReal (p a) • κ a) = ρ := by
    rw [← hsnd, ← hηmix, Measure.map_finset_sum' measurable_snd.aemeasurable]
    simp only [κ, Measure.map_smul _ measurable_snd.aemeasurable]
  have hκi (a : Ω) : Integrable id (κ a) := by
    by_cases ha : ENNReal.ofReal (p a) = 0
    · simpa only [κ, hηzero a ha, Measure.map_snd_prod, measure_univ, one_smul] using hρ
    · exact integrable_of_mixture (hκmix.symm ▸ hρ) ha
  have hηfi (a : Ω) : Integrable Prod.fst (η a) := by
    have hi : Integrable id ((η a).map Prod.fst) := hηfst a ▸ hν a
    exact hi.comp_measurable measurable_fst
  have hηsi (a : Ω) : Integrable Prod.snd (η a) := (hκi a).comp_measurable measurable_snd
  refine ⟨κ, r, fun a => by infer_instance, hκi, hκmix, fun a => ?_, ?_, ?_⟩
  · have hleft := integral_map (μ := η a) measurable_fst.aemeasurable
      (f := id) (hηfst a ▸ (hν a).aestronglyMeasurable)
    have hright := integral_map (μ := η a) measurable_snd.aemeasurable
      (f := id) (hκi a).aestronglyMeasurable
    simp only [id_eq] at hleft hright
    change (∫ xy : E × E, xy.1 - xy.2 ∂η a) + (∫ z, z ∂κ a) = ∫ y, y ∂ν a
    rw [integral_sub (hηfi a) (hηsi a), ← hleft, ← hright, hηfst, sub_add_cancel]
  · rw [← integral_fintype_mixture hp (hκmix.symm ▸ hρ), hκmix]
  · rw [← hηmix] at hcost ⊢
    rw [integral_fintype_mixture hp hcost]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : p a = 0
    · simp [ha]
    · have hpos : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm ha)
      have hc := integrable_of_mixture hcost ((ENNReal.ofReal_pos.mpr hpos).ne')
      exact mul_le_mul_of_nonneg_left (norm_integral_sq_le ((hηfi a).sub (hηsi a)) hc) (hp a)

/-- Condition a finite mixture on a finite observation, grouping components
that share an observed value. The component mean is the weighted mean in that
fiber. -/
theorem exists_grouped_mixture {Ω β E : Type*} [Fintype Ω] [Fintype β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (g : Ω → β) (ν : Ω → Measure E) (ρ : Measure E)
    [∀ a, IsProbabilityMeasure (ν a)] [IsProbabilityMeasure ρ]
    (hν : ∀ a, Integrable id (ν a)) (hρ : Integrable id ρ) :
    ∃ η : β → Measure E, (∀ b, IsProbabilityMeasure (η b)) ∧
      (∀ b, Integrable id (η b)) ∧
      (∑ b, ENNReal.ofReal (Posterior.marginal g p b) • η b) =
        (∑ a, ENNReal.ofReal (p a) • ν a) ∧
      ∀ b, 0 < Posterior.marginal g p b →
        (∫ y, y ∂η b) = (Posterior.marginal g p b)⁻¹ •
          ∑ a, if g a = b then p a • (∫ y, y ∂ν a) else 0 := by
  classical
  let w := fun b a => if g a = b then p a else 0
  let q := Posterior.marginal g p
  let u := fun b => ∑ a, ENNReal.ofReal (w b a) • ν a
  let η := fun b => if ENNReal.ofReal (q b) = 0 then ρ else (ENNReal.ofReal (q b))⁻¹ • u b
  have hw (b : β) (a : Ω) : 0 ≤ w b a := by
    dsimp [w]; split <;> simp [hp]
  have humass (b : β) : u b univ = ENNReal.ofReal (q b) := by
    change (∑ a, ENNReal.ofReal (w b a) • ν a) univ = ENNReal.ofReal (∑ a, w b a)
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun a _ => hw b a)]
    simp
  have hui (b : β) : Integrable id (u b) :=
    integrable_finsetSum_measure.mpr fun a _ => (hν a).smul_measure ENNReal.ofReal_ne_top
  refine ⟨η, fun b => ?_, fun b => ?_, ?_, fun b hb => ?_⟩
  · by_cases hb : ENNReal.ofReal (q b) = 0
    · simpa only [η, ite_eq_left hb] using (inferInstance : IsProbabilityMeasure ρ)
    · apply isProbabilityMeasure_iff.mpr
      simp only [η, ite_eq_right hb, smul_apply, humass, smul_eq_mul,
        ENNReal.inv_mul_cancel hb ENNReal.ofReal_ne_top]
  · by_cases hb : ENNReal.ofReal (q b) = 0
    · simpa only [η, ite_eq_left hb] using hρ
    · simp only [η, ite_eq_right hb]
      exact (hui b).smul_measure (ENNReal.inv_ne_top.mpr hb)
  · have hscale (b : β) : ENNReal.ofReal (q b) • η b = u b := by
      by_cases hb : ENNReal.ofReal (q b) = 0
      · have hu : u b = 0 := Measure.measure_univ_eq_zero.mp ((humass b).trans hb)
        rw [hb, zero_smul, hu]
      · simp only [η, ite_eq_right hb, smul_smul,
          ENNReal.mul_inv_cancel hb ENNReal.ofReal_ne_top, one_smul]
    change (∑ b, ENNReal.ofReal (q b) • η b) = _
    simp only [hscale]
    change (∑ b, ∑ a, ENNReal.ofReal (w b a) • ν a) = ∑ a, ENNReal.ofReal (p a) • ν a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (g a)]
    · simp [w]
    · intro b _ hb
      simp [w, Ne.symm hb]
    · simp
  · change (∫ y, y ∂η b) = (q b)⁻¹ • _
    change 0 < q b at hb
    have hb' : ENNReal.ofReal (q b) ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
    simp only [η, ite_eq_right hb', integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hb.le]
    have hi := integral_fintype_mixture (hw b) (hui b)
    simp only [id_eq] at hi
    rw [hi]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : g a = b <;> simp [w, ha]

end Networks.Heat
