import Networks.Cell
import Networks.ExactCalibration

/-!
The coherent output has general gain d_g. We apply the Gaussian estimates
to the scaled words. Their sum and difference together cost at most d_g².
-/
noncomputable section
namespace Networks.Exact

open MeasureTheory Letters.Channel Letters.Smoothed Letters.OutputDivergence
  ProbabilityTheory InformationTheory Letters.ScoreTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X H U : Ω → Space n}

/-- The deficit controls the scaled mismatch power for every gain up to one. -/
theorem scaled_deficit {g p e out : ℝ} (hg : g ^ 2 ≤ 1) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hpower : p + e ≤ g ^ 2) (hout : out ≤ Real.log (1 + p) / 2) :
    e / 4 ≤ D g - out := by
  have he' : e * (1 + g^2) ≤ 2 * e := by
    linarith only [mul_le_mul_of_nonneg_left hg he]
  have hratio : (1 + p) / (1 + g^2) ≤ 1 - e / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [he', hpower]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (1 + p) / (1 + g^2) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hlog
  unfold D
  linarith only [hratio, hlog, hout]

/-- Translated conditional-entropy bounds as in Networks.Cell. -/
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

theorem prediction {g : ℝ} (hg : g^2 ≤ 1) (hn : 0 < n)
    (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ)
    (pH : wordPower μ n H ≤ g^2) (pU : wordPower μ n U ≤ g^2) :
    coherentOutputGain μ H U ≤ D g ∧
    coherentLeftGain μ H U ≤ 2 * (D g - coherentOutputGain μ H U) ∧
    coherentRightGain μ H U ≤ 2 * (D g - coherentOutputGain μ H U) := by
  have he := wordPower_nonneg (μ := μ) (n := n) (by positivity) (coherentMismatch H U)
  have hp := wordPower_nonneg (μ := μ) (n := n) (by positivity) (coherentSignal H U)
  have hsum : wordPower μ n (coherentSignal H U) + wordPower μ n (coherentMismatch H U) ≤ g^2 := by
    have h := wordPower_half_add_sub n hH.aestronglyMeasurable hU.aestronglyMeasurable iH iU
    change wordPower μ n (coherentSignal H U) + wordPower μ n (coherentMismatch H U) = _ at h
    linarith only [h, pH, pU]
  have hS : Measurable (coherentSignal H U) := by unfold coherentSignal; fun_prop
  have hcap := gaussianSmoothedGain_le hn hS (coherentSignal_energy hH hU iH iU)
  have hdef := scaled_deficit hg hp he hsum hcap
  change _ ≤ D g - coherentOutputGain μ H U at hdef
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 1 + wordPower μ n (coherentMismatch H U) by positivity)
  refine ⟨by linarith only [hdef, he], ?_, ?_⟩
  · linarith only [coherentLeftGain_le hn hH hU iH iU, hlog, hdef]
  · linarith only [coherentRightGain_le hn hH hU iH iU, hlog, hdef]

theorem prediction_information {g I : ℝ} (hg : g^2 ≤ 1) (hn : 0 < n)
    (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ) (iU : Integrable (fun w => ‖U w‖ ^ 2) μ)
    (pH : wordPower μ n H ≤ g^2) (pU : wordPower μ n U ≤ g^2)
    (hfinite : info μ H U ≠ ⊤) (hdata : (info μ H U).toReal / n ≤ I) :
    D g - 5 * (D g - coherentOutputGain μ H U) ≤ I := by
  obtain ⟨_, hl, hr⟩ := prediction hg hn hH hU iH iU pH pU
  have hres := coherentCellInformationResidual hn hH hU iH iU hfinite
  linarith only [hl, hr, hres, hdata]

theorem Calibration.dg_sq_le_one {k : ℕ} {T C₀ K : ℝ}
    (A : Calibration k T C₀ K) (hs : T < 1 / (40 * (k : ℝ))) : (A.dg : ℝ)^2 ≤ 1 := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast A.hk
  have hT : T < 1/40 := hs.trans_le (by gcongr; nlinarith only [hk])
  by_contra! h
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hlog
  have hl := Real.log_lt_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) < 1 + (A.dg : ℝ)^2 by linarith)
  have hd := A.hdT.2
  unfold D at hd
  linarith only [hT, hlog, hl, hd]

end Networks.Exact
#print axioms Networks.Exact.prediction_information
