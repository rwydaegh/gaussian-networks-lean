import Networks.HeatReplaceLowTransportMoments

/-! Conditional second moments only require conditioning on positive-mass labels. -/

noncomputable section

namespace Networks.Heat.Resample

open MeasureTheory Letters.Channel Networks.Posterior
open scoped ENNReal Classical InnerProductSpace

variable {Ω J U : Type*} {A : Type} [Fintype Ω] [Fintype J] [Fintype A]
  [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSpace U] [MeasurableSpace A]

omit [Fintype Ω] [Fintype A] [MeasurableSpace Ω] [MeasurableSpace A] in
private theorem finiteKernelLaw_congr_nonzero (p : J → ℝ) (ν ν' : J → Measure U)
    (h : ∀ j, p j ≠ 0 → ν j = ν' j) : finiteKernelLaw p ν = finiteKernelLaw p ν' := by
  unfold finiteKernelLaw LupinMixture.mix
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : p j = 0
  · simp [hj]
  · simpa only using congrArg (fun m : Measure U => ENNReal.ofReal (p j) • m.map (Prod.mk j)) (h j hj)

omit [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSpace J] in
theorem wordNoiseLaw_congr_rest_nonzero (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (rest : Ω → J) (ν ν' : J → Measure U)
    (h : ∀ j, marginal rest p j ≠ 0 → ν j = ν' j) :
    wordNoiseLaw p rest ν = wordNoiseLaw p rest ν' := by
  apply finiteKernelLaw_congr_nonzero
  intro ω hω
  apply h
  have hm : p ω ≤ marginal rest p (rest ω) := by
    unfold marginal
    simpa using (Finset.single_le_sum
      (f := fun y => if rest y = rest ω then p y else 0)
      (fun y _ => by split <;> simp [hp y]) (Finset.mem_univ ω))
  exact ((lt_of_le_of_ne (hp ω) (Ne.symm hω)).trans_le hm).ne'

omit [MeasurableSpace Ω] in
theorem copyNoiseLaw_congr_rest_nonzero (m : ℕ) (p : Ω → ℝ) (observe : Ω → A)
    (rest : Ω → J) (ν ν' : J → Measure U)
    (h : ∀ j, marginal rest p j ≠ 0 → ν j = ν' j) :
    copyNoiseLaw m p observe rest ν = copyNoiseLaw m p observe rest ν' := by
  apply finiteKernelLaw_congr_nonzero
  intro s hs
  apply h
  intro hz
  exact hs (by simp [copyWeights, hz])

omit [Fintype A] [MeasurableSpace A] in
theorem memLp_cond_of_wordNoiseLaw {n : ℕ} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (rest : Ω → J) (hr : Measurable rest) (ν : J → Measure U)
    {f : J → U → Space n} (hf : Measurable (fun y : J × U => f y.1 y.2))
    (hL : MemLp (fun y : Ω × U => f (rest y.1) y.2) 2 (wordNoiseLaw p rest ν))
    (j : J) (hj : 0 < marginal rest p j) : MemLp (f j) 2 (ν j) := by
  let g : J × U → Space n := fun y => f y.1 y.2
  have hg : Measurable g := hf
  have hm := wordNoiseLaw_map_restNoise p hp rest hr ν
  have hmap : Measurable (fun y : Ω × U => (rest y.1, y.2)) :=
    (hr.comp measurable_fst).prodMk measurable_snd
  have hG := (memLp_map_measure_iff hg.aestronglyMeasurable hmap.aemeasurable).mpr hL
  rw [hm] at hG
  have hsq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hG
  unfold finiteKernelLaw LupinMixture.mix at hsq
  rw [← Measure.sum_fintype] at hsq
  have hsub := hsq.mono_measure (Measure.le_sum
    (fun z => ENNReal.ofReal (marginal rest p z) • (ν z).map (Prod.mk z)) j)
  have hc := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hj).ne'
    ENNReal.ofReal_ne_top).mp hsub
  have hsec : Measurable (f j) := hf.comp measurable_prodMk_left
  apply (memLp_two_iff_integrable_sq_norm hsec.aestronglyMeasurable).mpr
  exact (integrable_map_measure (hg.norm.pow_const 2).aestronglyMeasurable
    measurable_prodMk_left.aemeasurable).mp hc

/-- The ceiling used to average the low spectral matrices. -/
theorem copyCount_bounds {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let m := ⌈1 / ε⌉₊
    0 < m ∧ 1 / ε ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 / ε := by
  dsimp only
  have h := one_div_pos.mpr hε
  refine ⟨Nat.ceil_pos.mpr h, Nat.le_ceil _, ?_⟩
  have hinv : 1 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by simpa using hε₁)
  have hm := Nat.ceil_lt_add_one h.le
  rw [show (2 : ℝ) / ε = 1 / ε + 1 / ε by ring]
  exact hm.le.trans (add_le_add_right hinv _)

variable [MeasurableSingletonClass Ω] [MeasurableSingletonClass A]

set_option maxHeartbeats 600000 in
/-- The resampling identity only needs square integrability in the original
experiment. A null conditioning label has no contribution to either side. -/
theorem integral_copyNoiseLaw_inner_of_global {n m : ℕ} (hm : 0 < m) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → A) (rest : Ω → J) (hr : Measurable rest)
    (ν : J → Measure U) (M : A → Matrix (Fin n) (Fin n) ℝ)
    {δ : J → U → Space n} {G : U → Space n}
    (hδ : Measurable (fun z : J × U => δ z.1 z.2)) (hG : Measurable G)
    (hδ₂ : MemLp (fun z : Ω × U => δ (rest z.1) z.2) 2 (wordNoiseLaw p rest ν))
    (hG₂ : MemLp (fun z : Ω × U => G z.2) 2 (wordNoiseLaw p rest ν)) :
    (∫ y, ⟪δ y.1.1 y.2, (averageMatrix M y.1.2).toEuclideanLin (G y.2)⟫_ℝ
      ∂copyNoiseLaw m p observe rest ν) =
      ∫ y, ⟪δ (rest y.1) y.2, (M (observe y.1)).toEuclideanLin (G y.2)⟫_ℝ
        ∂wordNoiseLaw p rest ν := by
  let r := marginal rest p
  let ν' : J → Measure U := fun z => if r z = 0 then 0 else ν z
  have hν' (z : J) (hz : r z ≠ 0) : ν' z = ν z := by simp [ν', hz]
  have hrpos (z : J) (hz : r z ≠ 0) : 0 < r z :=
    lt_of_le_of_ne (HeatPosterior.marginal_nonneg hp rest z) hz.symm
  have hδ₂' (z : J) : MemLp (δ z) 2 (ν' z) := by
    by_cases hz : r z = 0
    · simp [ν', hz]
    · rw [hν' z hz]
      exact memLp_cond_of_wordNoiseLaw p hp rest hr ν hδ hδ₂ z (hrpos z hz)
  have hG₂' (z : J) : MemLp G 2 (ν' z) := by
    by_cases hz : r z = 0
    · simp [ν', hz]
    · rw [hν' z hz]
      exact memLp_cond_of_wordNoiseLaw p hp rest hr ν (f := fun _ => G)
        (hG.comp measurable_snd) hG₂ z (hrpos z hz)
  have he := integral_copyNoiseLaw_inner_rest hm p hp observe rest ν' M hδ hG hδ₂' hG₂'
  rwa [copyNoiseLaw_congr_rest_nonzero m p observe rest ν' ν hν',
    wordNoiseLaw_congr_rest_nonzero p hp rest ν' ν hν'] at he

end Networks.Heat.Resample
