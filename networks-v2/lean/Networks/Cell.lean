import Letters.ChannelInfo
import Letters.OutputDivergence
import Letters.ScoreTest
import Mathlib.Tactic

/-!
The scalar coherent-cell estimate in the parity relay converse. Rates and
entropy differences are in nats per channel use.
-/

noncomputable section

namespace Networks

open MeasureTheory

/-- Per-use second moment of a transmitted word. -/
def wordPower {Ω E : Type*} [MeasurableSpace Ω] [Norm E]
    (μ : Measure Ω) (n : ℝ) (X : Ω → E) : ℝ :=
  (∫ w, ‖X w‖ ^ 2 ∂μ) / n

section Power

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} {H U : Ω → E}

/-- The two received half-combinations have the same total energy as the two
input words divided by two. The input words may be correlated. -/
theorem wordPower_half_add_sub (n : ℝ)
    (hH : AEStronglyMeasurable H μ) (hU : AEStronglyMeasurable U μ)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ) :
    wordPower μ n (fun w => (1 / 2 : ℝ) • (H w + U w)) +
      wordPower μ n (fun w => (1 / 2 : ℝ) • (H w - U w)) =
        (wordPower μ n H + wordPower μ n U) / 2 := by
  have lH := (memLp_two_iff_integrable_sq_norm hH).mpr iH
  have lU := (memLp_two_iff_integrable_sq_norm hU).mpr iU
  have iadd : Integrable (fun w => ‖H w + U w‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hH.add hU)).mp (lH.add lU)
  have isub : Integrable (fun w => ‖H w - U w‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hH.sub hU)).mp (lH.sub lU)
  have he : (∫ w, (‖H w + U w‖ ^ 2 + ‖H w - U w‖ ^ 2) ∂μ) =
      (∫ w, 2 * (‖H w‖ ^ 2 + ‖U w‖ ^ 2) ∂μ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun w =>
      parallelogram_law_with_norm ℝ (H w) (U w))
  rw [integral_add iadd isub, integral_const_mul, integral_add iH iU] at he
  unfold wordPower
  simp only [norm_smul, mul_pow, integral_const_mul]
  rw [show ‖(1 / 2 : ℝ)‖ ^ 2 = 1 / 4 by norm_num [Real.norm_eq_abs]]
  linear_combination he * n⁻¹ / 4

omit [InnerProductSpace ℝ E] in
/-- Squared-error power is nonnegative. -/
theorem wordPower_nonneg {n : ℝ} (hn : 0 ≤ n) (X : Ω → E) :
    0 ≤ wordPower μ n X :=
  div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) hn

end Power

/-- The gap from the unit-power Gaussian cap dominates one quarter of
the normalized mismatch power. -/
theorem coherentDeficit {e p gain : ℝ} (hp : 0 ≤ p)
    (hpower : p + e ≤ 1) (hout : gain ≤ Real.log (1 + p) / 2) :
    e / 4 ≤ Real.log 2 / 2 - gain := by
  have hpos : 0 < (1 + p) / 2 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by positivity) (by norm_num)] at hlog
  linarith

/-- The coherent-cell penalty. `gain`, `left`, `right`, and `joint` are the
excesses over noise entropy for `D`, `D|H`, `D|U`, and `D|(H,U)`.
The nonnegative chain-rule residual is the conditional mutual information
between `H` and `U` given `D`. `hdata` is relay data processing. -/
theorem scalarCoherentLoss {e p gain left right joint relayInfo gateInfo : ℝ}
    (he : 0 ≤ e) (hp : 0 ≤ p) (hpower : p + e ≤ 1)
    (hout : gain ≤ Real.log (1 + p) / 2)
    (hleft : left ≤ Real.log (1 + e) / 2)
    (hright : right ≤ Real.log (1 + e) / 2)
    (hjoint : joint = 0)
    (hconditional : 0 ≤ relayInfo + left + right - gain - joint)
    (hdata : relayInfo ≤ gateInfo) :
    Real.log 2 / 2 - 5 * (Real.log 2 / 2 - gain) ≤ gateInfo := by
  have hdef := coherentDeficit hp hpower hout
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + e by positivity)
  linarith

section Gaussian

open Letters.Channel Letters.Smoothed Letters.OutputDivergence
  ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X H U : Ω → Space n}

private theorem gaussianOutputMoment (hX : Measurable X)
    (iX : Integrable (fun w => ‖X w‖ ^ 2) μ) :
    (∫ y, ‖y‖ ^ 2 ∂(μ.prod (stdGaussian (Space n))).map (fun w => X w.1 + w.2)) =
      (∫ w, ‖X w‖ ^ 2 ∂μ) + n := by
  let γ := stdGaussian (Space n)
  have hγ : Integrable (fun z : Space n => ‖z‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  have iX' := ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr iX).integrable
    (by norm_num)
  have iγ := ((memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr hγ).integrable
    (by norm_num)
  have hc : Integrable (fun w : Ω × Space n => ⟪X w.1, w.2⟫) (μ.prod γ) :=
    iX'.op_fst_snd (by fun_prop) ⟨1, fun x y => by
      simpa only [one_mul] using norm_inner_le_norm (𝕜 := ℝ) x y⟩ iγ
  have he : (∫ w : Ω × Space n, ⟪X w.1, w.2⟫ ∂μ.prod γ) = 0 := by
    change (∫ w : Ω × Space n, ⟪X w.1, id w.2⟫ ∂μ.prod γ) = 0
    have hb := integral_prod_bilin (innerSL ℝ) iX' iγ
    change (∫ w : Ω × Space n, ⟪X w.1, id w.2⟫ ∂μ.prod γ) = _ at hb
    rw [hb]
    simp [γ, integral_id_stdGaussian]
  have hm : Measurable (fun w : Ω × Space n => X w.1 + w.2) := by fun_prop
  rw [integral_map hm.aemeasurable (by fun_prop)]
  change (∫ w : Ω × Space n, ‖X w.1 + w.2‖ ^ 2 ∂μ.prod γ) = _
  simp_rw [norm_add_sq_real]
  rw [integral_add ((iX.comp_fst γ).fun_add (hc.const_mul 2)) (hγ.comp_snd μ),
    integral_add (iX.comp_fst γ) (hc.const_mul 2), integral_const_mul, he,
    integral_fun_fst (fun w => ‖X w‖ ^ 2), integral_fun_snd (fun z => ‖z‖ ^ 2),
    probReal_univ, probReal_univ, one_smul, one_smul]
  simp [γ, Letters.MarkFisher.second, Space]

/-- A fresh Gaussian observation of any square-integrable word has the usual
logarithmic entropy ceiling. The word can depend on arbitrarily correlated
input observations. -/
theorem gaussianSmoothedGain_le (hn : 0 < n) (hX : Measurable X)
    (iX : Integrable (fun w => ‖X w‖ ^ 2) μ) :
    (entropy μ X - noise n) / n ≤ Real.log (1 + wordPower μ n X) / 2 := by
  let p := wordPower μ n X
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ p := wordPower_nonneg hn'.le X
  have hb : 0 < 1 + p := by positivity
  have he := (divergence hX iX hb).2
  rw [gaussianOutputMoment hX iX, show Module.finrank ℝ (Space n) = n by simp [Space],
    Real.log_mul (show 2 * Real.pi ≠ 0 by positivity) hb.ne'] at he
  have hm : (∫ w, ‖X w‖ ^ 2 ∂μ) + n = (n : ℝ) * (1 + p) := by
    dsimp [p, wordPower]
    field_simp
    ring
  rw [hm, show (n : ℝ) * (1 + p) / (2 * (1 + p)) = (n : ℝ) / 2 by
    field_simp] at he
  have hk := ENNReal.toReal_nonneg (a := klDiv
    ((μ.prod (stdGaussian (Space n))).map (fun w => X w.1 + w.2))
    (Letters.GaussianList.gaussian (Space n) (1 + p)))
  rw [he] at hk
  unfold p at hk
  rw [noise_eq, div_le_iff₀ hn']
  linarith

/-- The received word before adding fresh noise in the coherent channel. -/
def coherentSignal (H U : Ω → Space n) : Ω → Space n :=
  fun w => (1 / 2 : ℝ) • (H w + U w)

/-- The residual signal after subtracting the second relay's word. -/
def coherentMismatch (H U : Ω → Space n) : Ω → Space n :=
  fun w => (1 / 2 : ℝ) • (H w - U w)

/-- The coherent output entropy above noise, in nats per channel use. -/
def coherentOutputGain (μ : Measure Ω) [IsProbabilityMeasure μ] (H U : Ω → Space n) : ℝ :=
  (entropy μ (coherentSignal H U) - noise n) / n

/-- The coherent output entropy given the first word, relative to noise. -/
def coherentLeftGain (μ : Measure Ω) [IsProbabilityMeasure μ] (H U : Ω → Space n) : ℝ :=
  (entropyGiven μ H (coherentSignal H U) - noise n) / n

/-- The coherent output entropy given the second word, relative to noise. -/
def coherentRightGain (μ : Measure Ω) [IsProbabilityMeasure μ] (H U : Ω → Space n) : ℝ :=
  (entropyGiven μ U (coherentSignal H U) - noise n) / n

omit [IsProbabilityMeasure μ] in
theorem coherentSignal_energy (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ) :
    Integrable (fun w => ‖coherentSignal H U w‖ ^ 2) μ := by
  have lH := (memLp_two_iff_integrable_sq_norm hH.aestronglyMeasurable).mpr iH
  have lU := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mpr iU
  have hm : Measurable (coherentSignal H U) := by
    unfold coherentSignal
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp ?_
  exact (lH.add lU).const_smul (1 / 2 : ℝ)

omit [IsProbabilityMeasure μ] in
theorem coherentMismatch_energy (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ) :
    Integrable (fun w => ‖coherentMismatch H U w‖ ^ 2) μ := by
  have lH := (memLp_two_iff_integrable_sq_norm hH.aestronglyMeasurable).mpr iH
  have lU := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mpr iU
  have hm : Measurable (coherentMismatch H U) := by
    unfold coherentMismatch
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp ?_
  exact (lH.sub lU).const_smul (1 / 2 : ℝ)

omit [IsProbabilityMeasure μ] in
theorem coherentWords_power (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ)
    (pH : wordPower μ n H ≤ 1) (pU : wordPower μ n U ≤ 1) :
    wordPower μ n (coherentSignal H U) + wordPower μ n (coherentMismatch H U) ≤ 1 := by
  have he := wordPower_half_add_sub n hH.aestronglyMeasurable hU.aestronglyMeasurable iH iU
  change wordPower μ n (coherentSignal H U) + wordPower μ n (coherentMismatch H U) = _ at he
  linarith

/-- A unit-power word from each relay gives a unit-power ceiling at the
coherent receiver. -/
theorem coherentOutputGain_le (hn : 0 < n) (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ)
    (pH : wordPower μ n H ≤ 1) (pU : wordPower μ n U ≤ 1) :
    coherentOutputGain μ H U ≤ Real.log 2 / 2 := by
  have hS : Measurable (coherentSignal H U) := by unfold coherentSignal; fun_prop
  have hcap := gaussianSmoothedGain_le hn hS (coherentSignal_energy hH hU iH iU)
  have hp := wordPower_nonneg (μ := μ) (n := n) (by positivity) (coherentSignal H U)
  have he := wordPower_nonneg (μ := μ) (n := n) (by positivity) (coherentMismatch H U)
  have hpower := coherentWords_power hH hU iH iU pH pU
  have hdef := coherentDeficit hp hpower hcap
  change _ ≤ Real.log 2 / 2 - coherentOutputGain μ H U at hdef
  linarith

private theorem coherentRightGain_le (hn : 0 < n) (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ) :
    coherentRightGain μ H U ≤ Real.log (1 + wordPower μ n (coherentMismatch H U)) / 2 := by
  have hR : Measurable (coherentMismatch H U) := by unfold coherentMismatch; fun_prop
  have iR := coherentMismatch_energy hH hU iH iU
  have hs : coherentSignal H U = fun w => coherentMismatch H U w + U w := by
    funext w
    unfold coherentSignal coherentMismatch
    module
  unfold coherentRightGain
  have htranslate := entropyGiven_translate (μ := μ) hU hR measurable_id
  simp only [id_eq] at htranslate
  rw [hs, htranslate]
  exact ((div_le_div_iff_of_pos_right (by positivity)).mpr
    (sub_le_sub_right (entropyGiven_le_entropy hU hR iR) _)).trans (gaussianSmoothedGain_le hn hR iR)

private theorem coherentLeftGain_le (hn : 0 < n) (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ) :
    coherentLeftGain μ H U ≤ Real.log (1 + wordPower μ n (coherentMismatch H U)) / 2 := by
  have hs : coherentSignal H U = coherentSignal U H := by
    funext w
    simp [coherentSignal, add_comm]
  have hr : coherentMismatch U H = fun w => -coherentMismatch H U w := by
    funext w
    simp [coherentMismatch, ← smul_neg, neg_sub]
  have he := coherentRightGain_le hn hU hH iU iH
  unfold coherentLeftGain
  unfold coherentRightGain at he
  rwa [← hs, hr, show wordPower μ n (fun w => -coherentMismatch H U w) =
    wordPower μ n (coherentMismatch H U) by simp [wordPower]] at he

/-- Conditioning on both relay words leaves only the noise entropy. -/
theorem coherentJointEntropy_eq_noise (hH : Measurable H) (hU : Measurable U) :
    entropyGiven μ (fun w => (H w, U w)) (coherentSignal H U) = noise n := by
  have hh := entropyGiven_translate (μ := μ) (hH.prodMk hU)
    (measurable_const (a := (0 : Space n)))
    (f := fun z : Space n × Space n => (1 / 2 : ℝ) • (z.1 + z.2)) (by fun_prop)
  simp only [zero_add] at hh
  unfold coherentSignal
  rw [hh, Letters.GaussianChannel.entropyGiven_indep (hH.prodMk hU) measurable_const
    (indepFun_const_left _ _)]
  simp [noise, entropy, density]

/-- The physical coherent receiver supplies the Gaussian ceilings and joint
conditional entropy in (5). The other hypotheses are the real-valued
conditional information inequality and relay data processing. -/
theorem coherentCellGaussianBound (hn : 0 < n) (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ)
    (pH : wordPower μ n H ≤ 1) (pU : wordPower μ n U ≤ 1) {relayInfo gateInfo : ℝ}
    (hconditional : 0 ≤ relayInfo + coherentLeftGain μ H U + coherentRightGain μ H U -
      coherentOutputGain μ H U)
    (hdata : relayInfo ≤ gateInfo) :
    Real.log 2 / 2 - 5 * (Real.log 2 / 2 - coherentOutputGain μ H U) ≤ gateInfo := by
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have hS : Measurable (coherentSignal H U) := by unfold coherentSignal; fun_prop
  exact scalarCoherentLoss
    (wordPower_nonneg (μ := μ) hn' (coherentMismatch H U))
    (wordPower_nonneg (μ := μ) hn' (coherentSignal H U))
    (coherentWords_power hH hU iH iU pH pU)
    (gaussianSmoothedGain_le hn hS (coherentSignal_energy hH hU iH iU))
    (coherentLeftGain_le hn hH hU iH iU)
    (coherentRightGain_le hn hH hU iH iU)
    (joint := 0) rfl (by simpa using hconditional) hdata

open Letters.ScoreTest

/-- Monotonicity of information when the observation retains one more coordinate. -/
theorem info_le_info_pair {Ξ A B C : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {F : Ξ → A} {G : Ξ → B} {J : Ξ → C}
    (hF : Measurable F) (hG : Measurable G) (hJ : Measurable J) :
    info ν F J ≤ info ν F (fun w => (G w, J w)) := by
  let f := Prod.map (id : A → A) (Prod.snd : B × C → C)
  have hf : Measurable f := measurable_id.prodMap measurable_snd
  have hk := klDiv_map_le (ν.map fun w => (F w, G w, J w))
    ((ν.map F).prod (ν.map fun w => (G w, J w))) hf
  unfold f at hk
  rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
    Measure.map_map measurable_snd (hG.prodMk hJ),
    Measure.map_map hf (hF.prodMk (hG.prodMk hJ))] at hk
  exact hk

/-- Apply the KL chain rule to the two relay words and the coherent output.
The reference law for the conditional information samples the output only
from the second word. The chain rule works for arbitrary relay word laws,
including discrete codebooks and laws with no joint density. -/
theorem coherentCellInformationResidual (hn : 0 < n) (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ)
    (hfinite : info μ H U ≠ ⊤) :
    0 ≤ (info μ H U).toReal / n + coherentLeftGain μ H U + coherentRightGain μ H U -
      coherentOutputGain μ H U := by
  let ν := μ.prod (stdGaussian (Space n))
  let L : Ω × Space n → Space n := H ∘ Prod.fst
  let R : Ω × Space n → Space n := U ∘ Prod.fst
  let D : Ω × Space n → Space n := fun w => coherentSignal H U w.1 + w.2
  have hL : Measurable L := hH.comp measurable_fst
  have hR : Measurable R := hU.comp measurable_fst
  have hS : Measurable (coherentSignal H U) := by unfold coherentSignal; fun_prop
  have hD : Measurable D := (hS.comp measurable_fst).add measurable_snd
  have iS := coherentSignal_energy hH hU iH iU
  have hi := info_le_info_pair (ν := ν) hL hR hD
  rw [info_chain hL hD hR] at hi
  have hV : info ν L R = info μ H U := by
    change info (μ.prod (stdGaussian (Space n))) (H ∘ Prod.fst) (U ∘ Prod.fst) = _
    have hm (W : Type) [MeasurableSpace W] (F : Ω → W) (hF : Measurable F) :
        (μ.prod (stdGaussian (Space n))).map (F ∘ Prod.fst) = μ.map F := by
      rw [← Measure.map_map hF measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    unfold info
    change klDiv ((μ.prod (stdGaussian (Space n))).map ((fun w => (H w, U w)) ∘ Prod.fst))
      (((μ.prod (stdGaussian (Space n))).map (H ∘ Prod.fst)).prod
        ((μ.prod (stdGaussian (Space n))).map (U ∘ Prod.fst))) = _
    rw [hm _ _ (hH.prodMk hU), hm _ _ hH, hm _ _ hU]
  rw [hV] at hi
  have hc := (information_eq (hH.prodMk hU) hS iS (measurable_snd (α := Space n))).2
  have hc' : conditionalInfo ν L D R =
      information ν (fun w => (L w, R w)) D (measurable_snd (α := Space n)) := rfl
  have hcfinite : conditionalInfo ν L D R ≠ ⊤ :=
    hc'.trans_ne ((information_eq (hH.prodMk hU) hS iS (measurable_snd (α := Space n))).1)
  have hf := ENNReal.add_ne_top.mpr ⟨hfinite, hcfinite⟩
  have hreal := ENNReal.toReal_mono hf hi
  rw [ENNReal.toReal_add hfinite hcfinite, hc'] at hreal
  change (info ν L D).toReal ≤ (info μ H U).toReal +
    (information ν ((fun w => (H w, U w)) ∘ Prod.fst) D measurable_snd).toReal at hreal
  rw [hc, coherentJointEntropy_eq_noise hH hU] at hreal
  have hleft := (labelled_klDiv hH hS iS).2
  have hmap : ν.map L = μ.map H := by
    unfold ν L
    rw [← Measure.map_map hH measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  unfold info at hreal
  rw [hmap] at hreal
  change (klDiv ((μ.prod (stdGaussian (Space n))).map
    (fun p => (H p.1, coherentSignal H U p.1 + p.2)))
    ((μ.map H).prod ((μ.prod (stdGaussian (Space n))).map
      (fun p => coherentSignal H U p.1 + p.2)))).toReal ≤ _ at hreal
  rw [hleft] at hreal
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change entropy μ (coherentSignal H U) - entropyGiven μ H (coherentSignal H U) ≤
    (info μ H U).toReal + (entropyGiven μ U (coherentSignal H U) - noise n) at hreal
  have hh : 0 ≤ (info μ H U).toReal + entropyGiven μ H (coherentSignal H U) +
      entropyGiven μ U (coherentSignal H U) - entropy μ (coherentSignal H U) - noise n := by
    linarith
  unfold coherentLeftGain coherentRightGain coherentOutputGain
  linear_combination div_nonneg hh hn'.le

/-- Scalar coherent penalty with the chain residual proved from finite KL
mutual information of the relay words. -/
theorem coherentCellGaussianBound_of_info (hn : 0 < n) (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ)
    (pH : wordPower μ n H ≤ 1) (pU : wordPower μ n U ≤ 1) {gateInfo : ℝ}
    (hfinite : info μ H U ≠ ⊤) (hdata : (info μ H U).toReal / n ≤ gateInfo) :
    Real.log 2 / 2 - 5 * (Real.log 2 / 2 - coherentOutputGain μ H U) ≤ gateInfo :=
  coherentCellGaussianBound hn hH hU iH iU pH pU
    (coherentCellInformationResidual hn hH hU iH iU hfinite) hdata

end Gaussian

end Networks
