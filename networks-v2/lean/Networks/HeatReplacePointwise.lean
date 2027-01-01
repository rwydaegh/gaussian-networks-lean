import Networks.HeatExperiment
import Networks.HeatReplaceTaylorEntropy
import Networks.HeatReplaceArithmetic

/-! The pointwise replacement estimate using the six score pairings. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory Letters.Channel Matrix Heat HeatFlow Lupin CoreScore
open scoped ENNReal MatrixOrder

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}

private theorem sigma_mul_Fstar (X : Experiment V n Δ ε l T) (i : V)
    (hF : 0 ≤ X.F i) : X.D i ≤ ε ^ 2 * X.Fstar i := by
  have hs : 0 < sigma ε l T ^ 2 := pow_pos X.reg.sigma_pos _
  have hx : 0 ≤ X.Fstar i := add_nonneg hF (div_nonneg (X.D_nonneg i) hs.le)
  calc
    X.D i ≤ (sigma ε l T ^ 2) * X.Fstar i := by
      unfold Experiment.Fstar
      rw [mul_add, mul_div_cancel₀ _ hs.ne']
      linarith only [mul_nonneg hs.le hF]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ X.reg.sigma_pos.le X.reg.sigma_eps _) hx

private theorem reference_lower (X : Experiment V n Δ ε l T) (i : V) {u : ℝ}
    (hu : 0 ≤ u) : (1 / 2 : ℝ) • (1 : CovMatrix n) ≤ replacementNoise (physicalR l)
      (physicalT l) (X.Z i) u := by
  have hsc : (1 / 2 : ℝ) ≤ physicalR l + u := by linarith only [X.reg.r_lo, hu]
  have h : (0 : CovMatrix n) ≤ (1 : CovMatrix n) := Matrix.PosSemidef.one.nonneg
  have hZ : (X.Z i).PosSemidef := Heat.spectralCap_posSemidef (by norm_num) (X.hH i)
  exact (smul_le_smul_of_nonneg_right hsc h).trans
    (le_add_of_nonneg_right (hZ.smul X.reg.links.t_pos.le).nonneg)

/-- Combine the replacement pairings with the Gaussian-mixture Taylor bound.
The pairing hypotheses are respectively the constant projection, the degrees
at least two, the mean linear term, the high spectral part, the change of
coupling for the low part, and the resampled low part. -/
theorem pointwise_of_coupling (X : Experiment V n Δ ε l T) (i : V) (α β u : ℝ)
    (hu : 0 ≤ u) {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (hmle : m ≤ 2 / ε)
    (hF : 0 ≤ X.F i)
    (μ : Measure (Space n × Space n))
    (hact : Measure.map Prod.fst μ = volume.withDensity (fun y =>
      ENNReal.ofReal (mixtureDensity X.q (fun ω => X.A i ω + Real.sqrt (physicalT l) • X.L i ω)
        ((physicalR l + u) • 1) y)))
    (href : Measure.map Prod.snd μ = volume.withDensity (fun y =>
      ENNReal.ofReal (mixtureDensity X.q (X.A i)
        (replacementNoise (physicalR l) (physicalT l) (X.Z i) u) y))) :
    let t := physicalT l
    let a := t / ε
    let F := X.Fstar i
    let D := X.D i
    let j := (X.vertex i α β).j u
    let Z := Real.sqrt (ε * t * F * j)
    let h := 1 + Real.sqrt (j / F)
    ∀ (z₀ z₂ zmean zhigh zchange zlow : ℝ),
      0 ≤ j →
      (∫ z, scorePairing X.q (X.A i) (replacementNoise (physicalR l) t (X.Z i) u) z ∂μ) =
        z₀ + z₂ + zmean + zhigh + zchange + zlow →
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂μ) ≤ K * (ε * F) →
      z₀ ≤ K * (ε * F + Z) →
      z₂ ≤ K * (a * Real.sqrt (ε * F * j)) →
      zmean ≤ K * (ε * F) →
      zhigh ≤ K * (Real.sqrt (ε ^ 2 * F) * Real.sqrt (a * j)) →
      zchange ≤ K * (Real.sqrt (a * D) * (Real.sqrt (a * j) + h * Real.sqrt (ε * F))) →
      zlow ≤ K * (Real.sqrt (ε * F) * Real.sqrt (a * ε * j + h ^ 2 * a * m * D)) →
      (X.vertex i α β).V u - (X.vertex i α β).U u ≤ 20 * K * (ε * F + Z) := by
  dsimp only
  intro z₀ z₂ zmean zhigh zchange zlow hj hsplit hcost hconst hres hmean hhigh hchange hlow
  let t := physicalT l
  let F := X.Fstar i
  let D := X.D i
  let j := (X.vertex i α β).j u
  let Z := Real.sqrt (ε * t * F * j)
  let B := ε * F + Z
  have he := X.reg.eps_pos
  have he₁ := X.reg.eps_one
  have ht : 0 ≤ t := X.reg.links.t_pos.le
  have hD : D ≤ ε ^ 2 * F := sigma_mul_Fstar X i hF
  have hF0 : 0 ≤ F := add_nonneg hF (div_nonneg (X.D_nonneg i) (sq_nonneg _))
  have hz : 0 ≤ Z := Real.sqrt_nonneg _
  have hbudget : ε * F ≤ B := le_add_of_nonneg_right hz
  have hhalf := reference_lower X i hu
  have hbase := (Matrix.PosDef.one : (1 : CovMatrix n).PosDef).smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hHp : (replacementNoise (physicalR l) t (X.Z i) u).PosDef := by
    simpa only [add_sub_cancel] using hbase.add_posSemidef (Matrix.le_iff.mp hhalf)
  have hr : 0 < physicalR l + u := by linarith only [X.reg.r_lo, hu]
  have hTaylor := h0_sub_le_scorePairing (X.A i) hHp hhalf X.hq.1 X.hq.2
    (fun ω => X.A i ω + Real.sqrt t • X.L i ω) (Matrix.PosDef.one.smul hr)
    X.hq.1 X.hq.2 μ hact href
  have hs : (X.vertex i α β).V u - (X.vertex i α β).U u ≤
      2 * (z₀ + z₂ + zmean + zhigh + zchange + zlow) + 2 * (K * (ε * F)) := by
    change (localVertex X.q (X.A i) (X.B i) (X.L i) (physicalR l) t α β (X.Z i) (X.w i)).V u -
      (localVertex X.q (X.A i) (X.B i) (X.L i) (physicalR l) t α β (X.Z i) (X.w i)).U u ≤ _
    rw [localVertex_replacement]
    rw [hsplit] at hTaylor
    linarith only [hTaylor, hcost]
  refine hs.trans ?_
  by_cases hFpos : 0 < F
  · have hs₂ : z₂ ≤ K * Z := hres.trans (mul_le_mul_of_nonneg_left
      (heatReplace_higher_hermite_bound he he₁ ht X.reg.t) hK)
    have hshigh : zhigh ≤ K * Z := hhigh.trans_eq (congrArg (K * ·)
      (heatReplace_high_centered_bound (t := t) (j := j) he hF0))
    have hsch : zchange ≤ K * (2 * B) := hchange.trans (mul_le_mul_of_nonneg_left
      (heatReplace_coupling_bound he he₁ ht X.reg.t hFpos hj hD) hK)
    have hslow : zlow ≤ K * (3 * B) := hlow.trans (mul_le_mul_of_nonneg_left
      (heatReplace_low_centered_bound he he₁ ht X.reg.t hFpos hj hD hm hmle) hK)
    change z₀ ≤ K * B at hconst
    change zmean ≤ K * (ε * F) at hmean
    change _ ≤ 20 * K * B
    have hcB := mul_le_mul_of_nonneg_left hbudget hK
    have hzB : K * Z ≤ K * B :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg he.le hF0)) hK
    linarith only [hconst, hs₂.trans hzB, hmean.trans hcB, hshigh.trans hzB, hsch, hslow, hcB]
  · have hFz : F = 0 := le_antisymm (le_of_not_gt hFpos) hF0
    have hDz : D = 0 := le_antisymm (hD.trans_eq (by rw [hFz, mul_zero])) (X.D_nonneg i)
    change z₀ ≤ K * B at hconst
    change z₂ ≤ K * (t / ε * Real.sqrt (ε * F * j)) at hres
    change zmean ≤ K * (ε * F) at hmean
    change zhigh ≤ K * (Real.sqrt (ε ^ 2 * F) * Real.sqrt (t / ε * j)) at hhigh
    change zchange ≤ K * (Real.sqrt (t / ε * D) *
      (Real.sqrt (t / ε * j) + (1 + Real.sqrt (j / F)) * Real.sqrt (ε * F))) at hchange
    change zlow ≤ K * (Real.sqrt (ε * F) * Real.sqrt
      (t / ε * ε * j + (1 + Real.sqrt (j / F)) ^ 2 * (t / ε) * m * D)) at hlow
    have hBz : B = 0 := by simp [B, Z, hFz]
    change _ + 2 * (K * (ε * F)) ≤ 20 * K * B
    simp only [hFz, hDz, hBz, mul_zero, zero_mul, Real.sqrt_zero] at *
    linarith only [hconst, hres, hmean, hhigh, hchange, hlow]

end Networks.HeatReplace
