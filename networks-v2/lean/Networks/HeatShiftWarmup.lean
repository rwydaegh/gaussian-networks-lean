import Networks.HeatShift
import Networks.HeatShiftNoiseLaws
import Networks.HeatReplaceTransport
import Letters.ListIndex

/-! The preliminary noisy observation in the weak-observation estimate. -/

noncomputable section

namespace Networks.Heat

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open Letters.Channel (Space)
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Replace the second coordinate conditionally on the first by an independent
Gaussian, then add a Gaussian with a common noise covariance. The transport cost
is controlled by divergence from the first marginal times the Gaussian. -/
theorem klDiv_gaussianSmooth_first_le {H R Y : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (hR : R.PosDef) (hY : Y.PosSemidef)
    {r : ℝ} (hr : 0 < r) (hRr : r • 1 ≤ R)
    (J : Measure (Space n × Space n)) [IsProbabilityMeasure J] :
    klDiv (gaussianSmooth (H + R) J.fst) (multivariateGaussian 0 (Y + R)) ≤
      klDiv (J.map (fun p => p.1 + p.2)) (multivariateGaussian 0 Y) +
        ENNReal.ofReal (‖H‖ / r) * klDiv J (J.fst.prod (multivariateGaussian 0 H)) := by
  obtain ⟨post, hpost, hη, hfst, hBG, hcost⟩ := HeatReplace.gaussian_transport_extend J
    (a := Prod.fst) (x := Prod.snd) measurable_fst measurable_snd hH
  let η := J ⊗ₘ post.comap (fun p : Space n × Space n => (p.1, p.2))
    (measurable_fst.prodMk measurable_snd)
  let : IsProbabilityMeasure η := hη
  let F : (Space n × Space n) × Space n → Space n × Space n :=
    fun p => (p.1.1 + p.1.2, p.1.1 + p.2)
  have hF : Measurable F := by unfold F; fun_prop
  let τ := η.map F
  have hτf : τ.fst = J.map (fun p => p.1 + p.2) := by
    change (η.map F).map Prod.fst = _
    rw [Measure.map_map measurable_fst hF]
    rw [show Prod.fst ∘ F = (fun p : Space n × Space n => p.1 + p.2) ∘ Prod.fst by rfl]
    rw [← Measure.map_map (by fun_prop) measurable_fst, hfst]
  have hτs : τ.snd = gaussianSmooth H J.fst := by
    change (η.map F).map Prod.snd = addNoise (multivariateGaussian 0 H) J.fst
    rw [Measure.map_map measurable_snd hF, addNoise_eq_map_prod]
    rw [show Prod.snd ∘ F = (fun p : Space n × Space n => p.1 + p.2) ∘
      (fun p : (Space n × Space n) × Space n => (p.1.1, p.2)) by rfl]
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hBG]
    rfl
  have h := klDiv_gaussianSmooth_shift_norm_sq hR hr hRr τ (multivariateGaussian 0 Y)
  rw [hτf, hτs, gaussianSmooth_gaussianSmooth hH.posSemidef hR.posSemidef,
    gaussianSmooth_gaussian hY hR.posSemidef] at h
  refine h.trans (add_le_add_right ?_ _)
  have he (xy : Space n × Space n) :
      ENNReal.ofReal (‖xy.2 - xy.1‖ ^ 2 / (2 * r)) =
        ENNReal.ofReal ((2 * r)⁻¹) * ENNReal.ofReal (‖xy.2 - xy.1‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hτcost : (∫⁻ xy, ENNReal.ofReal (‖xy.2 - xy.1‖ ^ 2) ∂τ) ≤
      ENNReal.ofReal (2 * ‖H‖) * klDiv J (J.fst.prod (multivariateGaussian 0 H)) := by
    rw [show τ = η.map F from rfl, lintegral_map (by fun_prop) hF]
    simp only [F, add_sub_add_left_eq_sub]
    change (∫⁻ p, ENNReal.ofReal (‖p.1.2 - p.2‖ ^ 2) ∂η) ≤
      ENNReal.ofReal (2 * ‖H‖) * klDiv (J.map id)
        (J.fst.prod (multivariateGaussian 0 H)) at hcost
    rw [Measure.map_id] at hcost
    simpa only [norm_sub_rev] using hcost
  calc
    _ ≤ ENNReal.ofReal ((2 * r)⁻¹) *
        (ENNReal.ofReal (2 * ‖H‖) * klDiv J (J.fst.prod (multivariateGaussian 0 H))) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp

end Networks.Heat
