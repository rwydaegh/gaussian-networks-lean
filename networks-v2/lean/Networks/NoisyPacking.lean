import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
Packing for noisy network coding, in nats.

The cut in each block is determined by the **previous** compression
indices. Hold the true trajectory fixed, and resample only rows addressed
by wrong previous indices (and the wrong source message). The selected
current indices need not be independent of other entries of their books.
The proof keeps all these entries on the frozen side of the estimate.
-/

noncomputable section

namespace Networks.NoisyPacking

open MeasureTheory
open scoped ENNReal Classical

section Refresh

variable {I : Type*} {X : I → Type*}

/-- Replace exactly the rows in `S` by rows of another table. -/
def refresh (S : Set I) (w v : ∀ i, X i) (i : I) : X i :=
  if i ∈ S then v i else w i

@[simp] theorem refresh_of_mem {S : Set I} (w v : ∀ i, X i) {i : I} (hi : i ∈ S) :
    refresh S w v i = v i := by simp [refresh, hi]

@[simp] theorem refresh_of_notMem {S : Set I} (w v : ∀ i, X i) {i : I} (hi : i ∉ S) :
    refresh S w v i = w i := by simp [refresh, hi]

variable [Fintype I] [∀ i, MeasurableSpace (X i)] (p : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (p i)]

/-- A fixed subset of the independent entries can be refreshed without
changing the joint law, even for different row types and distributions. -/
theorem measurePreserving_refresh (S : Set I) :
    MeasurePreserving (fun z : (∀ i, X i) × (∀ i, X i) => refresh S z.1 z.2)
      ((Measure.pi p).prod (Measure.pi p)) (Measure.pi p) := by
  have hm : Measurable (fun z : (∀ i, X i) × (∀ i, X i) => refresh S z.1 z.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i ∈ S
    · simpa only [refresh_of_mem _ _ h] using
        (show Measurable (fun z : (∀ i, X i) × (∀ i, X i) => z.2 i) from
          (measurable_pi_apply i).comp measurable_snd)
    · simpa only [refresh_of_notMem _ _ h] using
        (show Measurable (fun z : (∀ i, X i) × (∀ i, X i) => z.1 i) from
          (measurable_pi_apply i).comp measurable_fst)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let A (i : I) := if i ∈ S then Set.univ else s i
  let B (i : I) := if i ∈ S then s i else Set.univ
  have he : (fun z : (∀ i, X i) × (∀ i, X i) => refresh S z.1 z.2) ⁻¹'
      Set.univ.pi s = (Set.univ.pi A) ×ˢ (Set.univ.pi B) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    rw [← forall_and]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ S <;> simp [refresh, A, B, hi]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [A, B, hi]

end Refresh

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An exponential test whose null expectation is at most one. -/
theorem score_tail {f : Ω → ℝ} (hf : Measurable f)
    (hn : (∫⁻ v, ENNReal.ofReal (Real.exp (f v)) ∂μ) ≤ 1) (r : ℝ) :
    μ {v | r ≤ f v} ≤ ENNReal.ofReal (Real.exp (-r)) := by
  have h := meas_ge_le_lintegral_div (μ := μ)
    (hf.exp.ennreal_ofReal.aemeasurable) (ε := ENNReal.ofReal (Real.exp r))
    (by positivity) ENNReal.ofReal_ne_top
  refine le_trans (measure_mono fun v hv => ?_) (h.trans ?_)
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hv)
  · rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_left hn (ENNReal.ofReal (Real.exp r))⁻¹

/-- Single competing trajectory. The refresh map preserves the ambient law.
Membership in `E` (the true trajectory) cannot be created by changing these
rows. The test only has to be normalized for frozen tables in `E`. -/
theorem packing_of_refresh {V : Type*} [MeasurableSpace V]
    {ν : Measure V} [IsProbabilityMeasure ν]
    {g : Ω → V → Ω}
    (hg : MeasurePreserving (fun z : Ω × V => g z.1 z.2) (μ.prod ν) μ)
    {E A : Set Ω} (hE : MeasurableSet E) (hA : MeasurableSet A)
    (hfix : ∀ w v, g w v ∈ E → w ∈ E)
    (f : Ω → V → ℝ) (r : ℝ)
    (hf : ∀ w ∈ E, Measurable (f w))
    (hn : ∀ w ∈ E, (∫⁻ v, ENNReal.ofReal (Real.exp (f w v)) ∂ν) ≤ 1)
    (ht : ∀ w v, g w v ∈ E → g w v ∈ A → r ≤ f w v) :
    μ (E ∩ A) ≤ ENNReal.ofReal (Real.exp (-r)) * μ E := by
  let c := ENNReal.ofReal (Real.exp (-r))
  have he := hE.inter hA
  rw [← hg.measure_preimage he.nullMeasurableSet, Measure.prod_apply (hg.measurable he)]
  refine le_trans (b := ∫⁻ w, E.indicator (fun _ => c) w ∂μ) (lintegral_mono ?_) ?_
  · intro w
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      refine le_trans (measure_mono fun v hv => ?_) (score_tail (hf w hw) (hn w hw) r)
      exact ht w v hv.1 hv.2
    · rw [Set.indicator_of_notMem hw]
      refine le_trans (measure_mono (t := ∅) fun v hv => ?_) (by simp)
      exact (hw (hfix w v hv.1)).elim
  · rw [lintegral_indicator hE, setLIntegral_const]

end Tail

section Aggregation

variable {Ω T M A : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype T] [Fintype M] [Fintype A]

omit [IsProbabilityMeasure μ] in
private theorem union_le {J : Type*} [Fintype J] (E : J → Set Ω) :
    μ (⋃ j, E j) ≤ ∑ j, μ (E j) := by
  simpa only [tsum_fintype] using (measure_iUnion_le (μ := μ) E)

/-- The true trajectories are disjoint, and may omit trajectories where
encoding failed. Conditioning on their labels costs no exponential factor.
The competing messages and paths can overlap arbitrarily. -/
theorem packing_union (E : T → Set Ω) (accept : M → A → Set Ω)
    (m₀ : M) (r : T → M → A → ℝ) (C : ℝ)
    (hE : ∀ t, MeasurableSet (E t))
    (hd : Pairwise (Function.onFun Disjoint E))
    (hs : ∀ t m a, m ≠ m₀ →
      μ (E t ∩ accept m a) ≤ ENNReal.ofReal (Real.exp (-r t m a)) * μ (E t))
    (hC : ∀ t, ∑ m, ∑ a, Real.exp (-r t m a) ≤ C) :
    μ ((⋃ t, E t) ∩ {w | ∃ m a, m ≠ m₀ ∧ w ∈ accept m a}) ≤ ENNReal.ofReal C := by
  let B (t : T) (m : M) (a : A) := E t ∩ {w | m ≠ m₀ ∧ w ∈ accept m a}
  have hb (t : T) (m : M) (a : A) :
      μ (B t m a) ≤ ENNReal.ofReal (Real.exp (-r t m a)) * μ (E t) := by
    by_cases h : m ≠ m₀
    · simpa [B, h] using hs t m a h
    · simp [B, h]
  have hc (t : T) : μ (⋃ m, ⋃ a, B t m a) ≤ ENNReal.ofReal C * μ (E t) := by
    refine le_trans (union_le _) ?_
    refine le_trans (Finset.sum_le_sum fun m _ =>
      (union_le _).trans (Finset.sum_le_sum fun a _ => hb t m a)) ?_
    simp only [← Finset.sum_mul]
    apply mul_le_mul_left
    have h := ENNReal.ofReal_le_ofReal (hC t)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg
      fun _ _ => (Real.exp_pos _).le)] at h
    simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)] using h
  have ht : ∑ t, μ (E t) ≤ 1 := by
    have h := measure_iUnion (μ := μ) hd hE
    rw [tsum_fintype] at h
    rw [← h]
    exact prob_le_one
  refine le_trans (measure_mono (t := ⋃ t, ⋃ m, ⋃ a, B t m a) ?_) ?_
  · rintro w ⟨hw, m, a, hm, ha⟩
    obtain ⟨t, h⟩ := Set.mem_iUnion.mp hw
    exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨a, h, hm, ha⟩⟩⟩
  · refine (union_le _).trans ((Finset.sum_le_sum fun t _ => hc t).trans ?_)
    rw [← Finset.mul_sum]
    simpa using mul_le_mul_right ht (ENNReal.ofReal C)

end Aggregation

open ProbabilityTheory

/-- Independent block scores can be added, even if the cuts vary
from block to block. The same lemma applies within a block over time. -/
theorem sum_score_normalized {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (p : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (p i)] (f : ∀ i, X i → ℝ)
    (hf : ∀ i, Measurable (f i))
    (hn : ∀ i, (∫⁻ v, ENNReal.ofReal (Real.exp (f i v)) ∂p i) ≤ 1) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (∑ i, f i (v i))) ∂Measure.pi p) ≤ 1 := by
  let g (i : I) (v : X i) := ENNReal.ofReal (Real.exp (f i v))
  have hg (i : I) : Measurable (g i) := (hf i).exp.ennreal_ofReal
  have hi := iIndepFun_pi (μ := p) (X := g) (fun i => (hg i).aemeasurable)
  simp_rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    (fun i => (hg i).comp (measurable_pi_apply i))]
  refine Finset.prod_le_one fun i _ => ?_
  exact ((measurePreserving_eval p i).lintegral_comp (hg i)).le.trans (hn i)

end Networks.NoisyPacking
