import Networks.HeatReplaceLowMoment
import Networks.HeatReplaceLowTransport
import Networks.HeatReplaceArithmetic
import Networks.HeatCrossResolvent
import Networks.HeatNoise

/-! The averaged low coefficient in the physical resampling experiment. -/

noncomputable section

namespace Networks.Heat.Experiment

open MeasureTheory ProbabilityTheory Letters.Channel Matrix CoreScore Posterior LupinDiscrete
open HeatPosterior LupinPosterior Resample HeatReplace
open scoped Classical Matrix.Norms.L2Operator MatrixOrder InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {link : Links}
variable (X : Experiment V n Δ ε link T) (i : V)
variable {U : Type*} [MeasurableSpace U] {m : ℕ}

local notation "Eₙ" => Space n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "Aᵢ" => Alphabet X.S (i, false)
local notation "observe" => (fun x : X.Atom => x (i, false))
local notation "pᵢ" => marginal observe X.q

variable (ν : X.Rest i → Measure U)

private theorem copyNoise_gaussian_map {g : U → Eₙ} (hg : Measurable g) {R : Mat}
    (hG : (wordNoiseLaw X.q (X.rest i) ν).map (fun y => g y.2) = multivariateGaussian 0 R) :
    (copyNoiseLaw m X.q observe (X.rest i) ν).map (fun y => g y.2) = multivariateGaussian 0 R := by
  change (copyNoiseLaw m X.q observe (X.rest i) ν).map (g ∘ Prod.snd) = _
  rw [← Measure.map_map hg measurable_snd,
    copyNoiseLaw_map_ambient m X.q X.hq.1 observe (measurable_of_finite (X.rest i)) ν,
    Measure.map_map hg measurable_snd]
  exact hG

variable [∀ z, IsProbabilityMeasure (ν z)]

/-- For the centered low coefficients, conditional resampling costs the factor
`m⁻¹ + σ²` in squared Frobenius energy. -/
theorem low_copy_centeredLow_froSq_le (hm : 0 < m) (hmε : 1 / ε ≤ (m : ℝ))
    {M : Aᵢ → Mat} (hM : ∀ a, (M a).IsHermitian) (h : ℝ)
    {j : ℝ} (henergy : (∑ a, pᵢ a * froSq (M a)) ≤ 2 * j) :
    let Mc := centeredLow pᵢ h hM
    let μ := copyNoiseLaw m X.q observe (X.rest i) ν
    (∫ y, froSq (averageMatrix Mc y.1.2) ∂μ) ≤ 4 * ε * j := by
  let Mc := centeredLow pᵢ h hM
  let μ := copyNoiseLaw m X.q observe (X.rest i) ν
  have hp₀ : ∀ a, 0 ≤ pᵢ a := marginal_nonneg X.hq.1 _
  have hp₁ : ∑ a, pᵢ a = 1 := (marginal_sum X.q observe).trans X.hq.2
  have hmean (u v : Fin n) : binaryAverage X.q (fun ω => Mc (observe ω) u v) = 0 := by
    rw [binaryAverage, ← marginal_sum_mul X.q observe (fun a => Mc a u v)]
    have he := congrArg (fun N : Mat => N u v) (weighted_centeredLow_eq_zero (h := h) hM hp₁)
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using he
  have hi : (i, false) ∈ senders X.E i := by simp [senders, neighborhood]
  have hcorr : SmallCorrelation (sigma ε link T) X.q observe (X.rest i) := X.corr i (i, false) hi
  have hres := integral_copyNoiseLaw_frobeniusSq_le hm X.q X.hq.1 observe (X.rest i) ν
    (sigma ε link T) hcorr Mc hmean
  have hfrob (B : Mat) : frobeniusSq B = froSq B :=
    (froSq_eq_sum B).symm
  simp only [hfrob] at hres
  have hmass : (∫ y, froSq (Mc (observe y.1)) ∂wordNoiseLaw X.q (X.rest i) ν) =
      ∑ a, pᵢ a * froSq (Mc a) := by
    rw [wordNoiseLaw, integral_finiteKernelLaw X.q (ν ∘ X.rest i) X.hq.1
      (fun y : X.Atom × U => froSq (Mc (observe y.1)))
      ((measurable_of_finite (fun ω : X.Atom => froSq (Mc (observe ω)))).comp measurable_fst)
      (fun ω => by
        change Integrable (fun _ : U => froSq (Mc (observe ω))) (ν (X.rest i ω))
        exact integrable_const _)]
    simp only [binaryAverage, integral_const, Function.comp_apply, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    exact (marginal_sum_mul X.q observe (fun a => froSq (Mc a))).symm
  rw [hmass] at hres
  have hσ : sigma ε link T ^ 2 ≤ ε :=
    (pow_le_pow_left₀ X.reg.sigma_pos.le X.reg.sigma_eps 2).trans X.reg.eps_sq
  have hV : 0 ≤ ∑ a, pᵢ a * froSq (Mc a) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hp₀ a) (froSq_nonneg (Mc a))
  have hcoef := heatReplace_resample_variance_bound X.reg.eps_pos hmε hσ hV
  rw [one_div] at hcoef
  change (∫ y, froSq (averageMatrix Mc y.1.2) ∂μ) ≤ _
  calc
    _ ≤ _ := hres
    _ ≤ _ := hcoef
    _ ≤ (2 * ε) * (2 * j) := mul_le_mul_of_nonneg_left
      ((weighted_froSq_centeredLow_le (h := h) hM hp₀ hp₁).trans henergy) (by positivity [X.reg.eps_pos])
    _ = _ := by ring

/-- Average the centered low coefficient and apply it to the original
Gaussian in the copy experiment. This retains the conditional dependence
cost explicitly as the number of copies times local total correlation. -/
theorem low_copy_secondMoment_le (hm : 0 < m) (hmε : 1 / ε ≤ (m : ℝ))
    {M : Aᵢ → Mat} (hM : ∀ a, (M a).IsHermitian) {h : ℝ} (hh : 0 ≤ h)
    {j : ℝ} (hj : 0 ≤ j) (henergy : (∑ b, pᵢ b * froSq (M b)) ≤ 2 * j)
    {g : U → Eₙ} (hg : Measurable g) {R : Mat} (hR : R.PosDef) {a : ℝ}
    (ha : 0 ≤ a) (hRcap : ((2 * a) • (1 : Mat) - R).PosSemidef)
    (hG : (wordNoiseLaw X.q (X.rest i) ν).map (fun y => g y.2) = multivariateGaussian 0 R) :
    let Mc := centeredLow pᵢ h hM
    let μ := copyNoiseLaw m X.q observe (X.rest i) ν
    secondMoment μ (fun y => (averageMatrix Mc y.1.2).toEuclideanLin (g y.2)) ≤
      32 * (a * ε * j + h ^ 2 * a * ((m : ℝ) * X.D i)) := by
  let Mc := centeredLow pᵢ h hM
  let B : (Fin m → Aᵢ) → Mat := averageMatrix Mc
  let Ω := (X.Rest i × (Fin m → Aᵢ)) × U
  let μ : Measure Ω := copyNoiseLaw m X.q observe (X.rest i) ν
  let copy : Ω → (Fin m → Aᵢ) := fun y => y.1.2
  let G : Ω → Eₙ := fun y => g y.2
  have hcopy : Measurable copy := measurable_snd.comp measurable_fst
  have hGₘ : Measurable G := hg.comp measurable_snd
  obtain ⟨η, hη, hfst, hprod, _, hcost⟩ :=
    X.low_copy_gaussian_transport i (m := m) ν hg hR hG
  let _ : IsProbabilityMeasure η := hη
  have hMarg : μ.map G = multivariateGaussian (0 : Eₙ) R :=
    X.copyNoise_gaussian_map i (m := m) ν hg hG
  have hG₂ : MemLp G 2 μ :=
    IsGaussian.memLp_two_id.comp_measurePreserving ⟨hGₘ, hMarg⟩
  have hG₂' : MemLp (G ∘ Prod.fst) 2 η :=
    hG₂.comp_measurePreserving ⟨measurable_fst, hfst⟩
  have hprod' : η.map (fun y => ((copy ∘ Prod.fst) y, y.2)) =
      (η.map (copy ∘ Prod.fst)).prod (multivariateGaussian (0 : Eₙ) R) := by
    rw [← Measure.map_map hcopy measurable_fst, hfst]
    exact hprod
  have hB (x : Fin m → Aᵢ) : ‖B x‖ ≤ 2 * h := by
    have hp₀ : ∀ a, 0 ≤ pᵢ a := marginal_nonneg X.hq.1 _
    have hp₁ : ∑ a, pᵢ a = 1 := (marginal_sum X.q observe).trans X.hq.2
    exact norm_averageMatrix_le hm Mc (norm_centeredLow_le hM hp₀ hp₁ hh) x
  have hb := secondMoment_finiteMatrix_le_of_coupling B (hcopy.comp measurable_fst)
    (hGₘ.comp measurable_fst) measurable_snd hG₂' hR.posSemidef hRcap (by positivity) hB hprod'
  have hfstₘ : Measurable (Prod.fst : Ω × Eₙ → Ω) := measurable_fst
  have hf : (∫ y, froSq (B ((copy ∘ Prod.fst) y)) ∂η) ≤ 4 * ε * j := by
    have hr := integral_map (μ := η) hfstₘ.aemeasurable
      ((measurable_of_finite (fun x => froSq (B x))).comp hcopy).aestronglyMeasurable
    rw [hfst] at hr
    exact hr.symm.trans_le (X.low_copy_centeredLow_froSq_le i ν hm hmε hM h henergy)
  have hnorm := cross_opNorm_le_of_psd_le_smul_one (mul_nonneg (by norm_num) ha)
    hR.posSemidef (Matrix.le_iff.mpr hRcap)
  have hc : secondMoment η (fun y => (G ∘ Prod.fst) y - y.2) ≤ 4 * a * ((m : ℝ) * X.D i) := by
    refine hcost.trans ?_
    have hdn := X.D_nonneg i
    exact mul_le_mul_of_nonneg_right (by linarith only [hnorm]) (by positivity)
  have he : secondMoment η (fun y => (B ((copy ∘ Prod.fst) y)).toEuclideanLin
      ((G ∘ Prod.fst) y)) = secondMoment μ (fun y => (B (copy y)).toEuclideanLin (G y)) := by
    unfold secondMoment
    have hr := integral_map (μ := η) hfstₘ.aemeasurable
      ((measurable_projected B hcopy hGₘ).norm.pow_const 2).aestronglyMeasurable
    rw [hfst] at hr
    exact hr.symm
  rw [he] at hb
  change secondMoment μ (fun y => (B (copy y)).toEuclideanLin (G y)) ≤ _
  calc
    _ ≤ _ := hb
    _ ≤ 2 * (2 * a) * (4 * ε * j) + 2 * (2 * h) ^ 2 * (4 * a * ((m : ℝ) * X.D i)) :=
      add_le_add (mul_le_mul_of_nonneg_left hf (by positivity))
        (mul_le_mul_of_nonneg_left hc (by positivity))
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg ha X.reg.eps_pos.le) hj]

/-- Cauchy–Schwarz for the copy experiment at the original coupling cost.
The displacement may depend on the conditioning labels and the ambient noise. -/
theorem low_copy_bilinear_le (hm : 0 < m) (hmε : 1 / ε ≤ (m : ℝ))
    {M : Aᵢ → Mat} (hM : ∀ a, (M a).IsHermitian) {h : ℝ} (hh : 0 ≤ h)
    {j : ℝ} (hj : 0 ≤ j) (henergy : (∑ b, pᵢ b * froSq (M b)) ≤ 2 * j)
    {g : U → Eₙ} (hg : Measurable g) {R : Mat} (hR : R.PosDef) {a : ℝ}
    (ha : 0 ≤ a) (hRcap : ((2 * a) • (1 : Mat) - R).PosSemidef)
    (hG : (wordNoiseLaw X.q (X.rest i) ν).map (fun y => g y.2) = multivariateGaussian 0 R)
    {δ : X.Rest i → U → Eₙ} (hδ : Measurable (fun z : X.Rest i × U => δ z.1 z.2))
    (hδ₂ : MemLp (fun y : X.Atom × U => δ (X.rest i y.1) y.2) 2 (wordNoiseLaw X.q (X.rest i) ν))
    {Cδ : ℝ} (hCδ : 0 ≤ Cδ)
    (hδcost : secondMoment (wordNoiseLaw X.q (X.rest i) ν)
      (fun y : X.Atom × U => δ (X.rest i y.1) y.2) ≤ Cδ * (ε * X.Fstar i)) :
    let Mc := centeredLow pᵢ h hM
    let μ := copyNoiseLaw m X.q observe (X.rest i) ν
    |∫ y, ⟪δ y.1.1 y.2, (averageMatrix Mc y.1.2).toEuclideanLin (g y.2)⟫_ℝ ∂μ| ≤
      Real.sqrt (32 * Cδ) * (Real.sqrt (ε * X.Fstar i) *
        Real.sqrt (a * ε * j + h ^ 2 * a * ((m : ℝ) * X.D i))) := by
  let Mc := centeredLow pᵢ h hM
  let B : (Fin m → Aᵢ) → Mat := averageMatrix Mc
  let Ω := (X.Rest i × (Fin m → Aᵢ)) × U
  let μ : Measure Ω := copyNoiseLaw m X.q observe (X.rest i) ν
  let η := wordNoiseLaw X.q (X.rest i) ν
  let copy : Ω → (Fin m → Aᵢ) := fun y => y.1.2
  let G : Ω → Eₙ := fun y => g y.2
  let restμ : Ω → X.Rest i × U := fun y => (y.1.1, y.2)
  let restη : X.Atom × U → X.Rest i × U := fun y => (X.rest i y.1, y.2)
  let f : X.Rest i × U → Eₙ := fun y => δ y.1 y.2
  have hrμ : Measurable restμ :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hr : Measurable (X.rest i) := measurable_of_finite _
  have hrη : Measurable restη := (hr.comp measurable_fst).prodMk measurable_snd
  have hme : μ.map restμ = η.map restη :=
    (copyNoiseLaw_map_restNoise m X.q X.hq.1 observe (X.rest i) ν).trans
      (wordNoiseLaw_map_restNoise X.q X.hq.1 (X.rest i) hr ν).symm
  have hf₂ : MemLp (f ∘ restμ) 2 μ := by
    apply (memLp_map_measure_iff hδ.aestronglyMeasurable hrμ.aemeasurable).mp
    rw [hme]
    exact (memLp_map_measure_iff hδ.aestronglyMeasurable hrη.aemeasurable).mpr hδ₂
  have hf : secondMoment μ (f ∘ restμ) ≤ Cδ * (ε * X.Fstar i) := by
    have hfₘ : Measurable (fun y => ‖f y‖ ^ 2) := hδ.norm.pow_const 2
    have hcμ := integral_map (μ := μ) hrμ.aemeasurable hfₘ.aestronglyMeasurable
    have hcη := integral_map (μ := η) hrη.aemeasurable hfₘ.aestronglyMeasurable
    rw [hme] at hcμ
    exact (hcμ.symm.trans hcη).le.trans hδcost
  have hcopy : Measurable copy := measurable_snd.comp measurable_fst
  have hGₘ : Measurable G := hg.comp measurable_snd
  have hG₂ : MemLp G 2 μ := IsGaussian.memLp_two_id.comp_measurePreserving
    ⟨hGₘ, X.copyNoise_gaussian_map i (m := m) ν hg hG⟩
  have hB (x : Fin m → Aᵢ) : ‖B x‖ ≤ 2 * h := by
    have hp₀ : ∀ a, 0 ≤ pᵢ a := marginal_nonneg X.hq.1 _
    have hp₁ : ∑ a, pᵢ a = 1 := (marginal_sum X.q observe).trans X.hq.2
    exact norm_averageMatrix_le hm Mc (norm_centeredLow_le hM hp₀ hp₁ hh) x
  have hmoment := X.low_copy_secondMoment_le i ν hm hmε hM hh hj henergy hg hR ha hRcap hG
  change |∫ y, ⟪(f ∘ restμ) y, (B (copy y)).toEuclideanLin (G y)⟫_ℝ ∂μ| ≤ _
  calc
    _ ≤ _ := abs_integral_finiteMatrix_inner_le B hcopy hGₘ hG₂ hf₂ hB
    _ ≤ Real.sqrt (Cδ * (ε * X.Fstar i)) *
        Real.sqrt (32 * (a * ε * j + h ^ 2 * a * ((m : ℝ) * X.D i))) :=
      mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hmoment)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hCδ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32)]
      ring

end Networks.Heat.Experiment
