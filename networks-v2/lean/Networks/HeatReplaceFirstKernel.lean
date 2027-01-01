import Networks.HeatReplaceTransport
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Marginal transport by a kernel of one observed vector. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix
open scoped ENNReal Matrix.Norms.L2Operator RealInnerProductSpace

variable {n : ℕ}

local notation "E" => Space n

/-- The extension from a constant label gives a kernel of the smoothed observation alone. -/
theorem gaussian_transport_marginal_extend
    (μ : Measure E) [IsProbabilityMeasure μ] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (hKL : klDiv μ (multivariateGaussian 0 H) ≠ ∞) :
    ∃ (κ : Kernel E E) (_ : IsMarkovKernel κ),
      let η := μ ⊗ₘ κ
      η.map Prod.snd = multivariateGaussian 0 H ∧
      Integrable (fun z => ‖z.1 - z.2‖ ^ 2) η ∧
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂η) ≤
        2 * ‖H‖ * (klDiv μ (multivariateGaussian 0 H)).toReal := by
  let G := multivariateGaussian (0 : E) H
  let label : E → Unit := fun _ => ()
  let join : E → Unit × E := fun x => ((), x)
  have hl : Measurable label := measurable_const
  have hj : Measurable join := measurable_prodMk_left
  obtain ⟨post, hpost, _, _, hG, hcost⟩ :=
    gaussian_transport_extend μ hl measurable_id hH
  let κ := post.comap join hj
  let η := μ ⊗ₘ κ
  change η.map (fun p => ((), p.2)) = (μ.map label).prod G at hG
  change (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂η) ≤
    ENNReal.ofReal (2 * ‖H‖) * klDiv (μ.map join) ((μ.map label).prod G) at hcost
  have hlabel : μ.map label = Measure.dirac () := by
    simp [label, Measure.map_const]
  rw [hlabel, Measure.dirac_prod] at hcost hG
  have hD : klDiv (μ.map join) (G.map join) ≤ klDiv μ G := klDiv_map_le μ G hj
  change _ ≤ ENNReal.ofReal (2 * ‖H‖) * klDiv (μ.map join) (G.map join) at hcost
  have hcost' := hcost.trans (show
      ENNReal.ofReal (2 * ‖H‖) * klDiv (μ.map join) (G.map join) ≤
        ENNReal.ofReal (2 * ‖H‖) * klDiv μ G by gcongr)
  rw [← ENNReal.ofReal_toReal hKL,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖H‖)] at hcost'
  have hn : 0 ≤ᵐ[η] (fun z => ‖z.1 - z.2‖ ^ 2) := ae_of_all _ fun _ => sq_nonneg _
  have hi : Integrable (fun z => ‖z.1 - z.2‖ ^ 2) η :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hn).mpr (hcost'.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcost'
  refine ⟨κ, inferInstance, ?_, hi, hcost'⟩
  have he := congrArg (fun m : Measure (Unit × E) => m.map Prod.snd) hG
  have hg : Measurable (fun z : E × E => ((), z.2)) :=
    measurable_const.prodMk measurable_snd
  rw [Measure.map_map measurable_snd hg, Measure.map_map measurable_snd hj] at he
  change η.map Prod.snd = G.map id at he
  simpa only [Measure.map_id] using he

/-- Scaling a centered Gaussian scales its covariance by the square of the multiplier. -/
theorem map_smul_centered_gaussian {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (s : ℝ) :
    (multivariateGaussian (0 : E) H).map (fun x => s • x) =
      multivariateGaussian 0 (s ^ 2 • H) := by
  have hm : IsProbabilityMeasure ((multivariateGaussian (0 : E) H).map (fun x => s • x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply Measure.ext_of_charFun
  funext x
  have hq : (s • (x : Fin n → ℝ)) ⬝ᵥ (H *ᵥ (s • (x : Fin n → ℝ))) =
      s ^ 2 * ((x : Fin n → ℝ) ⬝ᵥ (H *ᵥ (x : Fin n → ℝ))) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, sq, smul_eq_mul]
  rw [charFun_map_smul, charFun_multivariateGaussian hH,
    charFun_multivariateGaussian (hH.smul (sq_nonneg s))]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← hq]
  rfl

end Networks.HeatReplace
