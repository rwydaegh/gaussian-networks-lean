import Networks.HeatReplaceFirstLaw
import Networks.HeatReplaceFirstRest
import Networks.HeatReplaceHighKL
import Networks.HeatReplaceArithmetic

/-! The first physical replacement coupling, at noise variance t / ε. -/

noncomputable section

open Letters.Channel MeasureTheory ProbabilityTheory Matrix
open Networks.CoreScore Networks.Lupin
open scoped ENNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Networks.Heat.Experiment

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {link : Links}
variable (X : Experiment V n Δ ε link T)

private theorem firstCovariance_unit (i : V) :
    (1 + ε • X.Z i).PosDef ∧ 1 + ε • X.Z i ≤ (2 : ℝ) • 1 := by
  have hZ := spectralCap_posSemidef (show (0 : ℝ) ≤ 3 / 20 by norm_num) (X.hH i)
  refine ⟨PosDef.one.add_posSemidef (hZ.smul X.reg.eps_pos.le), Matrix.le_iff.mpr ?_⟩
  have he : ε * (3 / 20 : ℝ) ≤ 1 := by linarith only [X.reg.eps_one]
  have hrem : ((1 - ε * (3 / 20 : ℝ)) • (1 : HeatFlow.CovMatrix n)).PosSemidef :=
    PosSemidef.one.smul (sub_nonneg.mpr he)
  have hcap : ((3 / 20 : ℝ) • (1 : HeatFlow.CovMatrix n) - X.Z i).PosSemidef :=
    spectralCap_le_identity _ (X.hH i)
  convert hrem.add (hcap.smul X.reg.eps_pos.le) using 1
  simp only [sub_smul, one_smul, smul_sub, smul_smul, two_smul]
  abel

private theorem first_budget_le (i : V) :
    let a := physicalT link / ε
    a * (ε * (∑ j ∈ neighborhood X.E i,
      (X.d j + X.w j + (ε + physicalXi link) * X.e j)) + X.D i) ≤ 3 * ε * X.Fstar i := by
  let t := physicalT link
  let a := t / ε
  let base := ∑ j ∈ neighborhood X.E i, (X.d j + X.w j)
  let deficit := ∑ j ∈ neighborhood X.E i, X.e j
  have ha : a * ε = t := div_mul_cancel₀ _ X.reg.eps_pos.ne'
  have hb : 0 ≤ base :=
    Finset.sum_nonneg fun j _ => add_nonneg (X.d_nonneg j) (X.w_nonneg j)
  have hd : 0 ≤ deficit := Finset.sum_nonneg fun j _ => X.e_nonneg j
  have hB : base + t * deficit = X.B₀ i := by
    simp only [base, deficit, B₀, Finset.mul_sum, ← Finset.sum_add_distrib, t]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : (∑ j ∈ neighborhood X.E i, (X.d j + X.w j + (ε + physicalXi link) * X.e j)) =
      base + (ε + physicalXi link) * deficit := by
    simp only [base, deficit, Finset.mul_sum, Finset.sum_add_distrib]
  have hcost := heatReplace_distance_bound X.reg.eps_pos X.reg.eps_one X.reg.links.t_pos.le
    X.reg.t (X.Fstar_nonneg i) (X.D_le_highPower_Fstar i) X.reg.xi hb hd
    (hB.le.trans ((X.B₀_le_F i).trans (X.F_le_Fstar i)))
  dsimp only
  rw [hsum]
  change a * (ε * (base + (ε + physicalXi link) * deficit) + X.D i) ≤ _
  rw [mul_add, ← mul_assoc, ha]
  exact hcost

set_option maxHeartbeats 1500000 in
/-- The conditional noise law depends only on the other words. The first
noise is independent of every atom, and the transported Gaussian is centered. -/
theorem first_replacement_coupling {C₀ : ℝ} (hC : 0 ≤ C₀) (hFaint : X.Faint C₀) (i : V) :
    ∃ (ν : X.Rest i → Measure (Space n × Space n)) (_ : ∀ j, IsProbabilityMeasure (ν j)),
      let a := physicalT link / ε
      let η := Resample.wordNoiseLaw X.q (X.rest i) ν
      let d : X.Atom × (Space n × Space n) → ℝ :=
        fun z => ‖Real.sqrt (physicalT link) • X.L i z.1 + z.2.1 - z.2.2‖ ^ 2
      (∀ j, (ν j).map Prod.fst = multivariateGaussian 0 (a • 1)) ∧
      η.map (fun z => z.2.2) = multivariateGaussian 0 (a • 1 + physicalT link • X.Z i) ∧
      Integrable d η ∧ (∫ z, d z ∂η) ≤ (12 * C₀) * ε * X.Fstar i := by
  let a := physicalT link / ε
  let H := 1 + ε • X.Z i
  have ha : 0 < a := div_pos X.reg.links.t_pos X.reg.eps_pos
  have hs : a * ε = physicalT link := div_mul_cancel₀ _ X.reg.eps_pos.ne'
  obtain ⟨hH, hHle⟩ := X.firstCovariance_unit i
  have hnorm : ‖H‖ ≤ 2 := cross_opNorm_le_of_psd_le_smul_one (by norm_num) hH.posSemidef hHle
  obtain ⟨ν, hν, hfst, hG, hint, hcost⟩ := HeatReplace.first_coupling_law X.hq.1 X.hq.2
    (X.rest i) (X.restInterference i) ha X.reg.eps_pos hH
  have htotal : a • H = a • 1 + physicalT link • X.Z i := by
    rw [show H = 1 + ε • X.Z i from rfl, smul_add, smul_smul, hs]
  have hL (ω : X.Atom) : X.restInterference i (X.rest i ω) = X.L i ω :=
    (congrFun (X.L_eq_restInterference i) ω).symm
  simp only [hs, hL] at hcost hint
  rw [htotal] at hG
  refine ⟨ν, hν, hfst, hG, hint, hcost.trans ?_⟩
  let f := mixtureDensity X.q (fun ω => Real.sqrt ε • X.L i ω) 1
  let B := ε * (∑ j ∈ neighborhood X.E i,
    (X.d j + X.w j + (ε + physicalXi link) * X.e j)) + X.D i
  have hkl : 0 ≤ densityKL f (gaussianDensity H) := by
    simpa only [sub_zero] using
      mixtureDensity_gaussian_KL_nonneg (fun ω => Real.sqrt ε • X.L i ω) 0 PosDef.one
        hH X.hq.1 X.hq.2
  have hbound : densityKL f (gaussianDensity H) ≤ C₀ * B :=
    hFaint i ε X.reg.eps_pos X.reg.faint_eps
  change a * (2 * ‖H‖ * densityKL f (gaussianDensity H)) ≤ _
  calc
    _ ≤ a * (4 * densityKL f (gaussianDensity H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hnorm]) hkl) ha.le
    _ ≤ a * (4 * (C₀ * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (by norm_num)) ha.le
    _ = (4 * C₀) * (a * B) := by ring
    _ ≤ (4 * C₀) * (3 * ε * X.Fstar i) :=
      mul_le_mul_of_nonneg_left (X.first_budget_le i) (by positivity)
    _ = _ := by ring

end Networks.Heat.Experiment
