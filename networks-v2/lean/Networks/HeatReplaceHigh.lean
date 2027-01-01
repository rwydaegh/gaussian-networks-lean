import Networks.HeatReplaceHighFinal
import Networks.HeatReplaceHighKL
import Networks.HeatReplaceHighWeak
import Networks.HeatReplaceInformation
import Networks.HeatReplaceLinearCenter

/-! Projected displacement on the high spectral directions of replacement. -/

noncomputable section

namespace Networks.Heat.Experiment

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix HeatReplace HeatFlow
open CoreScore Lupin LupinDiscrete
open scoped Classical ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

/-- The label of the local A word before applying the centered word map. -/
abbrev highLabel (i : V) (w : X.Atom) : Alphabet X.S (i, false) := w (i, false)

/-- The A-label distribution used for the independently sampled projection. -/
def highLabelLaw (i : V) : Measure (Alphabet X.S (i, false)) :=
  (law X.q).map (X.highLabel i)

instance (i : V) : IsProbabilityMeasure (X.highLabelLaw i) := by
  let : IsProbabilityMeasure (law X.q) := law_probability X.hq
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite (X.highLabel i)).aemeasurable).2
    inferInstance

private theorem memLp_high_signal (i : V) : MemLp (X.L i) 2 (law X.q) := by
  let : IsProbabilityMeasure (law X.q) := law_probability X.hq
  exact (memLp_two_iff_integrable_sq_norm (measurable_of_finite (X.L i)).aestronglyMeasurable).2
    Integrable.of_finite

/-- The Gaussian covariance used in the actual replacement coupling. -/
def highReplacementCov (i : V) : CovMatrix n := (physicalT l / ε) • 1 + physicalT l • X.Z i

theorem highReplacementCov_posSemidef (i : V) : (X.highReplacementCov i).PosSemidef :=
  (Matrix.PosSemidef.one.smul (div_nonneg X.reg.links.t_pos.le X.reg.eps_pos.le)).add
    ((spectralCap_posSemidef (by norm_num) (X.hH i)).smul X.reg.links.t_pos.le)

theorem highReplacementCov_upper (i : V) :
    ((2 * (physicalT l / ε)) • 1 - X.highReplacementCov i).PosSemidef := by
  let t := physicalT l
  let a := t / ε
  have ht : 0 ≤ t := X.reg.links.t_pos.le
  have hta : t ≤ a := (le_div_iff₀ X.reg.eps_pos).2
    (mul_le_of_le_one_right ht X.reg.eps_one)
  have he : t * (3 / 20 : ℝ) ≤ a := (mul_le_of_le_one_right ht (by norm_num)).trans hta
  have hrem : ((a - t * (3 / 20 : ℝ)) • (1 : CovMatrix n)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr he)
  have hcap : ((3 / 20 : ℝ) • (1 : CovMatrix n) - X.Z i).PosSemidef :=
    spectralCap_le_identity _ (X.hH i)
  change ((2 * a) • (1 : CovMatrix n) - (a • 1 + t • X.Z i)).PosSemidef
  convert hrem.add (hcap.smul ht) using 1
  rw [show 2 * a = a + a by ring, add_smul]
  simp only [sub_smul, smul_sub, smul_smul]
  abel

/-- Faint observation at power `ε²`, followed by conditional transport to a
Gaussian independent of the label, controls the projected interference energy. -/
theorem high_projected_signal_le_of_information (i : V) {C : ℝ}
    (hC : 0 ≤ C) (hFaint : X.Faint C)
    {U : Type*} {J : Type} [MeasurableSpace U] [MeasurableSpace J] [StandardBorelSpace J]
    [Fintype J] [MeasurableSingletonClass J] (μ : Measure U) [IsProbabilityMeasure μ]
    {a : U → J} {L : U → Space n} (ha : Measurable a) (hL : Measurable L) (hL₂ : MemLp L 2 μ)
    (hmap : μ.map L = (law X.q).map (X.L i))
    (hinfo : klDiv (μ.map (fun ω => (a ω, L ω))) ((μ.map a).prod (μ.map L)) ≤
      ENNReal.ofReal (X.D i))
    (P : J → CovMatrix n) (hP : ∀ j, (P j).IsHermitian) (hPP : ∀ j, P j * P j = P j)
    (hRank : (∫ j, (P j).trace ∂μ.map a) ≤ 2 * X.Fstar i) :
    physicalT l * secondMoment μ (fun w => (P (a w)).toEuclideanLin (L w)) ≤
      (24 * C + 14) * (ε ^ 2 * X.Fstar i) := by
  let t := physicalT l
  let v := ε ^ 2
  let K := C * X.highFaintBudget i + X.D i
  let R := X.highReference i
  let rank := ∫ j, (P j).trace ∂μ.map a
  let S := secondMoment μ (fun w => (P (a w)).toEuclideanLin (L w))
  let F := X.Fstar i
  have hv : 0 < v := sq_pos_of_pos X.reg.eps_pos
  have hratio0 : 0 ≤ t / v := div_nonneg X.reg.links.t_pos.le hv.le
  have hK : 0 ≤ K := add_nonneg (mul_nonneg hC (X.highFaintBudget_nonneg i)) (X.D_nonneg i)
  have hWeak : v * S ≤ 4 * ‖R‖ * K + 3 * rank :=
    projected_signal_le_of_fresh_gaussian_kl μ ha hL hL₂ P hP hPP hv.le
      (X.highReference_posDef i) (X.highReference_upper i) hK
      (X.highFaint_label_kl_le i hC hFaint μ ha hL hmap hinfo)
  have hBudget : t / v * K ≤ (3 * C + 1) * (v * F) := X.highFaint_labelBudget_scaled i hC
  have hKcost : (4 * ‖R‖) * (t / v * K) ≤ 8 * ((3 * C + 1) * (v * F)) := calc
    _ ≤ 8 * (t / v * K) := mul_le_mul_of_nonneg_right
      (by linarith only [X.highReference_norm_le i]) (mul_nonneg hratio0 hK)
    _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by norm_num)
  have hRcost : t / v * rank ≤ 2 * (v * F) := calc
    _ ≤ t / v * (2 * F) := mul_le_mul_of_nonneg_left hRank hratio0
    _ ≤ v * (2 * F) := mul_le_mul_of_nonneg_right X.t_over_highPower_le
      (mul_nonneg (by norm_num) (X.Fstar_nonneg i))
    _ = _ := by ring
  change t * S ≤ (24 * C + 14) * (v * F)
  calc
    _ = t / v * (v * S) := by field_simp [hv.ne']
    _ ≤ t / v * (4 * ‖R‖ * K + 3 * rank) := mul_le_mul_of_nonneg_left hWeak hratio0
    _ = (4 * ‖R‖) * (t / v * K) + 3 * (t / v * rank) := by ring
    _ ≤ _ := by linarith only [hKcost, hRcost]

variable {U : Type*} [MeasurableSpace U]

private theorem projected_rank_nonneg (i : V) (P : Alphabet X.S (i, false) → CovMatrix n)
    (hP : ∀ j, (P j).IsHermitian) (hPP : ∀ j, P j * P j = P j) :
    0 ≤ ∫ j, (P j).trace ∂X.highLabelLaw i := by
  apply integral_nonneg
  intro j
  have h := posSemidef_conjTranspose_mul_self (P j)
  rw [(hP j).eq, hPP j] at h
  exact h.trace_nonneg

/-- The high spectral estimate on the final coupling, using the original A label. -/
theorem high_projected_displacement_le (i : V) {C : ℝ} (hC : 0 ≤ C) (hFaint : X.Faint C)
    (μ : Measure U) [IsProbabilityMeasure μ] {f : U → X.Atom} (hf : Measurable f)
    (fLaw : μ.map f = law X.q) (P : Alphabet X.S (i, false) → CovMatrix n)
    (hP : ∀ j, (P j).IsHermitian) (hPP : ∀ j, P j * P j = P j)
    {Z G : U → Space n} (hZ : Measurable Z) (hG : Measurable G)
    (hnoise : μ.map (fun w => (X.highLabel i (f w), Z w)) = (X.highLabelLaw i).prod
      (multivariateGaussian 0 ((physicalT l / ε) • (1 : CovMatrix n))))
    (href : μ.map (fun w => (X.highLabel i (f w), G w)) = (X.highLabelLaw i).prod
      (multivariateGaussian 0 (X.highReplacementCov i)))
    (hRank : (∫ j, (P j).trace ∂X.highLabelLaw i) ≤ 2 * X.Fstar i) :
    secondMoment μ (fun w => (P (X.highLabel i (f w))).toEuclideanLin
      (Real.sqrt (physicalT l) • X.L i (f w) + Z w - G w)) ≤
      (72 * C + 60) * (ε ^ 2 * X.Fstar i) := by
  let a := X.highLabel i ∘ f
  let L := X.L i ∘ f
  have hla : Measurable (X.highLabel i) := measurable_of_finite _
  have hls : Measurable (X.L i) := measurable_of_finite _
  have ha : Measurable a := hla.comp hf
  have hL : Measurable L := hls.comp hf
  have hL₂ : MemLp L 2 μ := (X.memLp_high_signal i).comp_measurePreserving ⟨hf, fLaw⟩
  have haLaw : μ.map a = X.highLabelLaw i := by
    rw [show a = X.highLabel i ∘ f from rfl, ← Measure.map_map hla hf, fLaw]
    rfl
  have hLLaw : μ.map L = (law X.q).map (X.L i) := by
    rw [show L = X.L i ∘ f from rfl, ← Measure.map_map hls hf, fLaw]
  have hInfo : klDiv (μ.map (fun ω => (a ω, L ω))) ((μ.map a).prod (μ.map L)) ≤ ENNReal.ofReal (X.D i) := by
    have h := Measure.map_map (hla.prodMk hls) hf (μ := μ)
    rw [fLaw] at h
    change (law X.q).map (fun ω => (X.highLabel i ω, X.L i ω)) = μ.map (fun ω => (a ω, L ω)) at h
    rw [haLaw, hLLaw, ← h]
    exact X.local_A_interference_information_le i
  have hSignal := X.high_projected_signal_le_of_information i hC hFaint μ ha hL hL₂ hLLaw hInfo P hP hPP
    (haLaw.symm ▸ hRank)
  have hDisp := projected_replacement_displacement_le P hP hPP ha hL hZ hG hL₂
    (div_nonneg X.reg.links.t_pos.le X.reg.eps_pos.le) X.reg.links.t_pos.le
    (X.highReplacementCov_posSemidef i) (X.highReplacementCov_upper i)
    (haLaw.symm ▸ hnoise) (haLaw.symm ▸ href) hSignal
  rw [haLaw] at hDisp
  have hNoise : (physicalT l / ε) * (∫ j, (P j).trace ∂X.highLabelLaw i) ≤
      ε ^ 2 * (2 * X.Fstar i) := mul_le_mul X.high_noise_share_le hRank
    (X.projected_rank_nonneg i P hP hPP) (sq_nonneg ε)
  change secondMoment μ (fun w => (P (a w)).toEuclideanLin
    (Real.sqrt (physicalT l) • L w + Z w - G w)) ≤ _
  linarith only [hDisp, hNoise]

/-- The high spectral estimate with the A label redrawn independently of
all variables of the final coupling. -/
theorem high_projected_displacement_indep_le (i : V) {C : ℝ} (hC : 0 ≤ C) (hFaint : X.Faint C)
    (μ : Measure U) [IsProbabilityMeasure μ] {f : U → X.Atom} (hf : Measurable f)
    (fLaw : μ.map f = law X.q) (P : Alphabet X.S (i, false) → CovMatrix n)
    (hP : ∀ j, (P j).IsHermitian) (hPP : ∀ j, P j * P j = P j)
    {Z G : U → Space n} (hZ : Measurable Z) (hG : Measurable G)
    (hnoise : μ.map Z = multivariateGaussian 0 ((physicalT l / ε) • (1 : CovMatrix n)))
    (href : μ.map G = multivariateGaussian 0 (X.highReplacementCov i))
    (hRank : (∫ j, (P j).trace ∂X.highLabelLaw i) ≤ 2 * X.Fstar i) :
    secondMoment (μ.prod (X.highLabelLaw i)) (fun w => (P w.2).toEuclideanLin
      (Real.sqrt (physicalT l) • X.L i (f w.1) + Z w.1 - G w.1)) ≤
      (72 * C + 60) * (ε ^ 2 * X.Fstar i) := by
  let ν := X.highLabelLaw i
  let L := X.L i ∘ f
  have hls : Measurable (X.L i) := measurable_of_finite _
  have hL : Measurable L := hls.comp hf
  have hL₂ : MemLp L 2 μ := (X.memLp_high_signal i).comp_measurePreserving ⟨hf, fLaw⟩
  have haLaw : (μ.prod ν).map Prod.snd = ν := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hLLaw : (μ.prod ν).map (L ∘ Prod.fst) = (law X.q).map (X.L i) := by
    rw [← Measure.map_map hL measurable_fst, measurePreserving_fst.map_eq]
    change μ.map (X.L i ∘ f) = _
    rw [← Measure.map_map hls hf, fLaw]
  have hInfo : klDiv ((μ.prod ν).map (fun w => (w.2, L w.1)))
      (((μ.prod ν).map Prod.snd).prod ((μ.prod ν).map (L ∘ Prod.fst))) ≤ ENNReal.ofReal (X.D i) := by
    rw [independent_copy_joint ν hL, haLaw, ← Measure.map_map hL measurable_fst,
      measurePreserving_fst.map_eq, klDiv_self]
    exact zero_le
  have hSignal := X.high_projected_signal_le_of_information i hC hFaint (μ.prod ν) measurable_snd
    (hL.comp measurable_fst) (hL₂.comp_fst ν) hLLaw hInfo P hP hPP (haLaw.symm ▸ hRank)
  have hDisp := projected_replacement_displacement_independent_le ν P hP hPP hL hZ hG hL₂
    (div_nonneg X.reg.links.t_pos.le X.reg.eps_pos.le) X.reg.links.t_pos.le
    (X.highReplacementCov_posSemidef i) (X.highReplacementCov_upper i) hnoise href hSignal
  have hNoise : (physicalT l / ε) * (∫ j, (P j).trace ∂X.highLabelLaw i) ≤
      ε ^ 2 * (2 * X.Fstar i) := mul_le_mul X.high_noise_share_le hRank
    (X.projected_rank_nonneg i P hP hPP) (sq_nonneg ε)
  change secondMoment (μ.prod ν) (fun w => (P w.2).toEuclideanLin
    (Real.sqrt (physicalT l) • L w.1 + Z w.1 - G w.1)) ≤ _
  linarith only [hDisp, hNoise]

end Networks.Heat.Experiment

namespace Networks.HeatReplace

open MeasureTheory Matrix Letters.Channel HeatFlow
open scoped Classical

/-- The expected trace of the high projection is controlled by the Bessel
bound on the mean squared Frobenius norm. -/
theorem highProjection_expected_rank_le {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {n : ℕ} (ν : Measure J) [IsProbabilityMeasure ν]
    {M : J → CovMatrix n} (hM : ∀ a, (M a).IsHermitian) {F j : ℝ} (hF : 0 < F) (hj : 0 ≤ j)
    (henergy : (∫ a, froSq (M a) ∂ν) ≤ 2 * j) :
    (∫ a, (highProjection (1 + Real.sqrt (j / F)) (hM a)).trace ∂ν) ≤ 2 * F := by
  rw [integral_fintype Integrable.of_finite] at henergy ⊢
  simp only [smul_eq_mul] at henergy ⊢
  simp only [trace_highProjection]
  exact weighted_rank_highProjection_le_budget hM (fun _ => ENNReal.toReal_nonneg) hF hj henergy

end Networks.HeatReplace
