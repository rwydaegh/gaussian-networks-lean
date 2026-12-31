import Networks.CoreKL

/-!
The energy and Gaussian-smoothed entropy of a finite posterior mixture.
The cost of revealing a class is charged once per positive output entropy.
-/

noncomputable section

namespace Networks.LupinMixture

open Letters Letters.Channel Letters.Smoothed MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

variable {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]

/-- Recover the prior by averaging its class laws. -/
def mix (w : κ → ℝ) (P : κ → Measure Ω) : Measure Ω :=
  ∑ k, ENNReal.ofReal (w k) • P k

theorem mix_apply (w : κ → ℝ) (P : κ → Measure Ω) (s : Set Ω) :
    mix w P s = ∑ k, ENNReal.ofReal (w k) * P k s := by
  simp [mix, smul_apply, smul_eq_mul]

theorem probability_mix (w : κ → ℝ) (P : κ → Measure Ω) [∀ k, IsProbabilityMeasure (P k)]
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    IsProbabilityMeasure (mix w P) := by
  constructor
  rw [mix_apply w P Set.univ]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw k), hsum, ENNReal.ofReal_one]

private theorem weighted_le_mix (w : κ → ℝ) (P : κ → Measure Ω) (k : κ) :
    ENNReal.ofReal (w k) • P k ≤ mix w P := by
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [smul_apply, smul_eq_mul, mix_apply w P s]
  exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (w j) * P j s)
    (fun _ _ => zero_le) (Finset.mem_univ k)

theorem integrable_mix (w : κ → ℝ) (P : κ → Measure Ω) {f : Ω → ℝ}
    (hf : ∀ k, Integrable f (P k)) : Integrable f (mix w P) :=
  integrable_finsetSum_measure.mpr (fun k _ => (hf k).smul_measure ENNReal.ofReal_ne_top)

/-- Energy and all other integrable real expectations average over classes. -/
theorem integral_mix (w : κ → ℝ) (P : κ → Measure Ω) (hw : ∀ k, 0 ≤ w k)
    {f : Ω → ℝ} (hf : ∀ k, Integrable f (P k)) :
    (∫ x, f x ∂mix w P) = ∑ k, w k * ∫ x, f x ∂P k := by
  unfold mix
  rw [integral_finsetSum_measure (fun k _ => (hf k).smul_measure ENNReal.ofReal_ne_top)]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (hw _), smul_eq_mul]

private theorem lintegral_mix (w : κ → ℝ) (P : κ → Measure Ω) (f : Ω → ℝ≥0∞) :
    (∫⁻ x, f x ∂mix w P) = ∑ k, ENNReal.ofReal (w k) * ∫⁻ x, f x ∂P k := by
  simp_rw [mix, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]

/-- The expected KL divergence from the posterior class law to the prior. -/
def information (w : κ → ℝ) (P : κ → Measure Ω) : ℝ :=
  ∑ k, w k * (klDiv (P k) (mix w P)).toReal

private theorem class_ac (w : κ → ℝ) (P : κ → Measure Ω) {k : κ} (hw : 0 < w k) :
    P k ≪ mix w P :=
  (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hw).ne').trans
    (Measure.absolutelyContinuous_of_le (weighted_le_mix w P k))

theorem class_klDiv_ne_top (w : κ → ℝ) (P : κ → Measure Ω)
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure (mix w P)]
    {k : κ} (hw : 0 < w k) : klDiv (P k) (mix w P) ≠ ∞ := by
  have ha := class_ac w P hw
  refine klDiv_ne_top ha ((integrable_klFun_rnDeriv_iff ha).mp ?_)
  have hr := Measure.rnDeriv_smul_left_of_ne_top (P k) (mix w P)
    (ENNReal.ofReal_ne_top (r := w k))
  have hm := Measure.rnDeriv_le_one_of_le (weighted_le_mix w P k)
  have he : ∀ᵐ x ∂mix w P, ((P k).rnDeriv (mix w P) x).toReal ∈ Set.Icc 0 (1 / w k) := by
    filter_upwards [hr, hm] with x hx hle
    have hh : ENNReal.ofReal (w k) * (P k).rnDeriv (mix w P) x ≤ 1 := by
      simpa only [hx, Pi.smul_apply, smul_eq_mul, Pi.one_apply] using hle
    have hh' := ENNReal.toReal_mono ENNReal.one_ne_top hh
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le, ENNReal.toReal_one] at hh'
    exact ⟨ENNReal.toReal_nonneg, (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using hh')⟩
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1 / w k)).bddAbove_image
      continuous_klFun.norm.continuousOn
  refine (integrable_const B).mono' (continuous_klFun.measurable.comp
    (Measure.measurable_rnDeriv (P k) (mix w P)).ennreal_toReal).aestronglyMeasurable ?_
  filter_upwards [he] with x hx
  exact hB ⟨_, hx, rfl⟩

section Transcript

variable [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- The probability law of the transcript label. -/
def labelLaw (w : κ → ℝ) : Measure κ :=
  mix w (fun k => Measure.dirac k)

/-- Draw the transcript label, then draw the words from its posterior law. -/
def joint (w : κ → ℝ) (P : κ → Measure Ω) : Measure (κ × Ω) :=
  labelLaw w ⊗ₘ Kernel.ofFunOfCountable P

omit [MeasurableSingletonClass κ] in
private theorem probability_labelLaw (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) : IsProbabilityMeasure (labelLaw w) :=
  probability_mix w (fun k => Measure.dirac k) hw hsum

theorem joint_fst (w : κ → ℝ) (P : κ → Measure Ω) [∀ k, IsProbabilityMeasure (P k)]
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    (joint w P).fst = labelLaw w := by
  let := probability_labelLaw w hw hsum
  let C := Kernel.ofFunOfCountable P
  let : IsMarkovKernel C := ⟨inferInstanceAs (∀ k, IsProbabilityMeasure (P k))⟩
  exact Measure.fst_compProd (labelLaw w) C

theorem joint_snd (w : κ → ℝ) (P : κ → Measure Ω) [∀ k, IsProbabilityMeasure (P k)]
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    (joint w P).snd = mix w P := by
  let := probability_labelLaw w hw hsum
  let C := Kernel.ofFunOfCountable P
  let : IsMarkovKernel C := ⟨inferInstanceAs (∀ k, IsProbabilityMeasure (P k))⟩
  change (labelLaw w ⊗ₘ C).snd = mix w P
  rw [Measure.snd_compProd]
  ext s hs
  rw [Measure.bind_apply hs C.aemeasurable, labelLaw, lintegral_mix, mix_apply]
  simp only [lintegral_dirac]
  rfl

/-- The averaged class KL is exactly the mutual information between the
transcript and the words, in ordinary nats. -/
theorem information_eq_transcript_klDiv (w : κ → ℝ) (P : κ → Measure Ω)
    [∀ k, IsProbabilityMeasure (P k)] (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) :
    let J := joint w P
    klDiv J (J.fst.prod J.snd) ≠ ∞ ∧ information w P = (klDiv J (J.fst.prod J.snd)).toReal := by
  let := probability_labelLaw w (fun k => (hw k).le) hsum
  let := probability_mix w P (fun k => (hw k).le) hsum
  let L := labelLaw w
  let C := Kernel.ofFunOfCountable P
  let R := Kernel.const κ (mix w P)
  let : IsMarkovKernel C := ⟨inferInstanceAs (∀ k, IsProbabilityMeasure (P k))⟩
  have ha : L ⊗ₘ C ≪ L ⊗ₘ R :=
    Measure.AbsolutelyContinuous.compProd_right (ae_of_all _ fun k => class_ac w P (hw k))
  have hs : klDiv (L ⊗ₘ C) (L ⊗ₘ R) =
      ∑ k, ENNReal.ofReal (w k) * klDiv (P k) (mix w P) := by
    rw [klDiv_eq_lintegral_klFun_of_ac ha]
    calc
      _ = ∫⁻ p, ENNReal.ofReal (klFun ((C.rnDeriv R p.1 p.2).toReal)) ∂(L ⊗ₘ R) := by
        apply lintegral_congr_ae
        filter_upwards [rnDeriv_measure_compProd_right L C R] with p hp
        rw [hp]
      _ = _ := by
        have hm : Measurable (fun p : κ × Ω => ENNReal.ofReal (klFun ((C.rnDeriv R p.1 p.2).toReal))) :=
          (continuous_klFun.measurable.comp (Kernel.measurable_rnDeriv C R).ennreal_toReal).ennreal_ofReal
        rw [Measure.lintegral_compProd hm]
        change (∫⁻ k, ∫⁻ x, ENNReal.ofReal (klFun ((C.rnDeriv R k x).toReal)) ∂mix w P
          ∂mix w (fun k => Measure.dirac k)) = _
        rw [lintegral_mix]
        simp only [lintegral_dirac]
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        rw [klDiv_eq_lintegral_klFun_of_ac (class_ac w P (hw k))]
        apply lintegral_congr_ae
        filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := C) (η := R) (a := k)] with x hx
        rw [hx]
        rfl
  have hn (k : κ) : ENNReal.ofReal (w k) * klDiv (P k) (mix w P) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (class_klDiv_ne_top w P (hw k))
  dsimp only
  rw [joint_fst w P (fun k => (hw k).le) hsum, joint_snd w P (fun k => (hw k).le) hsum,
    ← Measure.compProd_const]
  change klDiv (L ⊗ₘ C) (L ⊗ₘ R) ≠ ∞ ∧ information w P = (klDiv (L ⊗ₘ C) (L ⊗ₘ R)).toReal
  rw [hs, ENNReal.toReal_sum (fun k _ => hn k)]
  refine ⟨ENNReal.sum_ne_top.mpr (fun k _ => hn k), ?_⟩
  simp only [information, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw _).le]

end Transcript

section Noise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : Ω → E}

/-- The output law when independent unit Gaussian noise is added. -/
def noisy (P : Measure Ω) (f : Ω → E) : Measure E :=
  (P.prod (stdGaussian E)).map (fun p => f p.1 + p.2)

private theorem measurable_add_noise (hf : Measurable f) :
    Measurable (fun p : Ω × E => f p.1 + p.2) :=
  (hf.comp measurable_fst).add measurable_snd

private theorem noisy_mix (w : κ → ℝ) (P : κ → Measure Ω)
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure (mix w P)] (hf : Measurable f) :
    noisy (mix w P) f = mix w (fun k => noisy (P k) f) := by
  ext s hs
  unfold noisy
  rw [mix_apply w _ s]
  simp_rw [Measure.map_apply (measurable_add_noise hf) hs,
    Measure.prod_apply (measurable_add_noise hf hs)]
  apply lintegral_mix

private theorem integrable_loss {P : Measure Ω} [IsProbabilityMeasure P] (hf : Measurable f)
    (hm : Integrable (fun x => ‖f x‖ ^ 2) P) :
    Integrable (fun y => -Real.log (density P f y)) (noisy P f) := by
  have hd := measurable_density (μ := P) hf
  rw [noisy, observation_law hf, integrable_withDensity_iff_integrable_smul'
    hd.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (density_pos hf _).le]
    using integrable_entropy hf hm

private theorem entropy_eq_loss {P : Measure Ω} [IsProbabilityMeasure P] (hf : Measurable f) :
    entropy P f = ∫ y, -Real.log (density P f y) ∂noisy P f := by
  have hm : Measurable (fun y => -Real.log (density P f y)) :=
    (measurable_density (μ := P) hf).log.neg
  rw [noisy, integral_map (measurable_add_noise hf).aemeasurable hm.aestronglyMeasurable,
    entropy_eq hf]

/-- Entropy gain from mixing equals the class information in the noisy output. -/
theorem entropy_sub_average_eq_information (w : κ → ℝ) (P : κ → Measure Ω)
    [∀ k, IsProbabilityMeasure (P k)] (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1)
    (hf : Measurable f) (hm : ∀ k, Integrable (fun x => ‖f x‖ ^ 2) (P k)) :
    entropy (mix w P) f - ∑ k, w k * entropy (P k) f =
      information w (fun k => noisy (P k) f) := by
  let := probability_mix w P (fun k => (hw k).le) hsum
  let Y := fun k => noisy (P k) f
  have hmix : noisy (mix w P) f = mix w Y := noisy_mix w P hf
  let g := fun y => -Real.log (density (mix w P) f y)
  have hg : Integrable g (noisy (mix w P) f) :=
    integrable_loss hf (integrable_mix w P hm)
  have hcross (k : κ) : Integrable g (Y k) := by
    rw [hmix] at hg
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (hw k)).ne'
      ENNReal.ofReal_ne_top).mp (hg.mono_measure (weighted_le_mix w Y k))
  have hk (k : κ) : (klDiv (Y k) (noisy (mix w P) f)).toReal =
      (∫ y, g y ∂Y k) - entropy (P k) f := by
    have h := kl_of_densities (measurable_density (μ := P k) hf)
      (measurable_density (μ := mix w P) hf) (density_pos (μ := P k) hf)
      (density_pos (μ := mix w P) hf) (observation_law (μ := P k) hf)
      (observation_law (μ := mix w P) hf) (integrable_loss hf (hm k)) (hcross k)
    rw [entropy_eq_loss hf]
    exact h.2
  rw [entropy_eq_loss hf]
  change (∫ y, g y ∂noisy (mix w P) f) - _ = information w Y
  rw [hmix, integral_mix w Y (fun k => (hw k).le) hcross]
  unfold information
  simp_rw [← hmix, hk, mul_sub, Finset.sum_sub_distrib]

/-- The mixture entropy is at least the average class entropy. Its increase is
at most the information in the class about the input words. -/
theorem entropy_sub_average_bounds (w : κ → ℝ) (P : κ → Measure Ω)
    [∀ k, IsProbabilityMeasure (P k)] (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1)
    (hf : Measurable f) (hm : ∀ k, Integrable (fun x => ‖f x‖ ^ 2) (P k)) :
    0 ≤ entropy (mix w P) f - ∑ k, w k * entropy (P k) f ∧
    entropy (mix w P) f - ∑ k, w k * entropy (P k) f ≤ information w P := by
  let := probability_mix w P (fun k => (hw k).le) hsum
  rw [entropy_sub_average_eq_information w P hw hsum hf hm]
  constructor
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le ENNReal.toReal_nonneg
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (hw k).le
  rw [← noisy_mix w P hf]
  have h := klDiv_map_le ((P k).prod (stdGaussian E))
    ((mix w P).prod (stdGaussian E)) (measurable_add_noise hf)
  have hp (Q R : Measure Ω) [IsFiniteMeasure Q] [IsFiniteMeasure R] :
      klDiv (Q.prod (stdGaussian E)) (R.prod (stdGaussian E)) = klDiv Q R := by
    simpa only [Measure.compProd_const] using
      klDiv_compProd_left Q R (Kernel.const Ω (stdGaussian E))
  rw [hp] at h
  exact ENNReal.toReal_mono (class_klDiv_ne_top w P (hw k)) h

end Noise

section Score

variable {ι : Type} [Fintype ι] {n : ℕ} (H : Networks.ScalarIC ι)

private theorem signal_energy (P : Measure (ι → Space n))
    (hm : ∀ i, Integrable (fun x => ‖x i‖ ^ 2) P) (i : ι) :
    Integrable (fun x => ‖H.signal x i‖ ^ 2) P ∧
    Integrable (fun x => ‖H.interference x i‖ ^ 2) P := by
  let a := fun j (x : ι → Space n) => (H.gain i j : ℝ) • x j
  have ha (j : ι) : MemLp (a j) 2 P :=
    ((memLp_two_iff_integrable_sq_norm (measurable_pi_apply j).aestronglyMeasurable).mpr
      (hm j)).const_smul (H.gain i j : ℝ)
  have hs : MemLp (fun x => H.signal x i) 2 P :=
    memLp_finsetSum (f := a) Finset.univ (fun j _ => ha j)
  exact ⟨(memLp_two_iff_integrable_sq_norm (H.measurable_signal i).aestronglyMeasurable).mp hs,
    (memLp_two_iff_integrable_sq_norm
      (H.measurable_interference i).aestronglyMeasurable).mp (hs.sub (ha i))⟩

/-- Revealing the class charges at most one copy of its information to a receiver. -/
theorem score_le (w : κ → ℝ) (P : κ → Measure (ι → Space n))
    [∀ k, IsProbabilityMeasure (P k)] (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1)
    (hp : ∀ k i, Integrable (fun x => ‖x i‖ ^ 2) (P k)) (i : ι) :
    H.score (mix w P) i ≤ (∑ k, w k * H.score (P k) i) + information w P := by
  have ha := (entropy_sub_average_bounds w P hw hsum (H.measurable_signal i)
    (fun k => (signal_energy H (P k) (hp k) i).1)).2
  have hb := (entropy_sub_average_bounds w P hw hsum (H.measurable_interference i)
    (fun k => (signal_energy H (P k) (hp k) i).2)).1
  simp only [ScalarIC.score, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Summing over the receivers charges one class information per positive entropy. -/
theorem sum_score_le (w : κ → ℝ) (P : κ → Measure (ι → Space n))
    [∀ k, IsProbabilityMeasure (P k)] (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1)
    (hp : ∀ k i, Integrable (fun x => ‖x i‖ ^ 2) (P k)) :
    (∑ i, H.score (mix w P) i) ≤
      (∑ k, w k * ∑ i, H.score (P k) i) + (Fintype.card ι : ℝ) * information w P := by
  calc
    _ ≤ ∑ i, ((∑ k, w k * H.score (P k) i) + information w P) :=
      Finset.sum_le_sum fun i _ => score_le H w P hw hsum hp i
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_comm]
      simp_rw [Finset.mul_sum]

end Score

end Networks.LupinMixture
