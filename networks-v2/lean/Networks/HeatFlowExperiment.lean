import Networks.HeatFlowPaths
import Networks.HeatFlowVLower
import Networks.HeatFlowSegment
import Networks.HeatNoise
import Networks.HeatTransportAffine

/-! The physical covariance paths of a centered experiment. Positivity,
de Bruijn derivatives, the original-path lower bound, and the final segment
bound follow from the finite-law hypotheses of `Experiment`. -/

noncomputable section

namespace Networks.Heat.Experiment

open CoreScore Lupin Matrix Letters.Channel MeasureTheory HeatFlow Set
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {link : Links}
variable (X : Experiment V n Δ ε link T)

theorem Z_posSemidef (i : V) : (X.Z i).PosSemidef :=
  spectralCap_posSemidef (by norm_num) (X.hH i)

theorem Z_le_cap (i : V) : ((3 / 20 : ℝ) • (1 : CovMatrix n) - X.Z i).PosSemidef :=
  spectralCap_le_identity _ (X.hH i)

include X in
theorem unitNoise_posDef {u : ℝ} (hu : 0 ≤ u) :
    (((physicalR link + u) : ℝ) • (1 : CovMatrix n)).PosDef := by
  apply PosDef.one.smul
  linarith [X.reg.r_lo]

theorem replacementNoise_floor (i : V) {u : ℝ} (hu : 0 ≤ u) :
    (replacementNoise (physicalR link) (physicalT link) (X.Z i) u -
      (1 / 2 : ℝ) • (1 : CovMatrix n)).PosSemidef := by
  have hs : 0 ≤ physicalR link + u - 1 / 2 := by linarith [X.reg.r_lo]
  have hh := (PosSemidef.one.smul hs).add ((X.Z_posSemidef i).smul X.reg.links.t_pos.le)
  convert hh using 1
  simp only [replacementNoise, sub_smul]
  abel

theorem replacementNoise_posDef (i : V) {u : ℝ} (hu : 0 ≤ u) :
    (replacementNoise (physicalR link) (physicalT link) (X.Z i) u).PosDef :=
  (X.unitNoise_posDef hu).add_posSemidef ((X.Z_posSemidef i).smul X.reg.links.t_pos.le)

theorem replacementReference_posDef (i : V) {u : ℝ} (hu : 0 ≤ u) :
    ((physicalR link + u) • 1 + X.C i + physicalT link • X.Z i).PosDef :=
  ((X.unitNoise_posDef hu).add_posSemidef (X.hC i)).add_posSemidef
    ((X.Z_posSemidef i).smul X.reg.links.t_pos.le)

theorem replacementReference_floor (i : V) {u : ℝ} (hu : 0 ≤ u) :
    ((physicalR link + u) • 1 + X.C i + physicalT link • X.Z i -
      (1 / 2 : ℝ) • (1 : CovMatrix n)).PosSemidef := by
  convert (X.replacementNoise_floor i hu).add (X.hC i) using 1
  simp only [replacementNoise]
  abel

theorem segmentNoise_floor (i : V) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (segmentNoise (physicalR link) (physicalT link) (X.Z i) x -
      (1 / 2 : ℝ) • (1 : CovMatrix n)).PosSemidef := by
  have hs : 0 ≤ (1 / 100 : ℝ) * physicalT link :=
    mul_nonneg (by norm_num) X.reg.links.t_pos.le
  have hh : ((1 / 2 : ℝ) • (1 : CovMatrix n)).PosSemidef :=
    PosSemidef.one.smul (by norm_num)
  have h₁ := hh.smul (sub_nonneg.mpr hx.2)
  have h₂ := (X.replacementNoise_floor i hs).smul hx.1
  convert h₁.add h₂ using 1
  simp only [segmentNoise]
  module

theorem segmentNoise_posDef (i : V) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (segmentNoise (physicalR link) (physicalT link) (X.Z i) x).PosDef := by
  have hh : ((1 / 2 : ℝ) • (1 : CovMatrix n)).PosDef := PosDef.one.smul (by norm_num)
  convert hh.add_posSemidef (X.segmentNoise_floor i hx) using 1
  abel

theorem segment_velocity_isHermitian (i : V) :
    (replacementNoise (physicalR link) (physicalT link) (X.Z i)
      ((1 / 100) * physicalT link) - 1).IsHermitian := by
  have hs : 0 ≤ (1 / 100 : ℝ) * physicalT link :=
    mul_nonneg (by norm_num) X.reg.links.t_pos.le
  exact (X.replacementNoise_posDef i hs).isHermitian.sub isHermitian_one

theorem segment_slope (i : V) :
    ((-(33 / 100 : ℝ) * physicalT link) • (1 : CovMatrix n) -
      (replacementNoise (physicalR link) (physicalT link) (X.Z i)
        ((1 / 100) * physicalT link) - 1)).PosSemidef := by
  have hg : 0 ≤ (draftGamma link - 49 / 100) * physicalT link :=
    mul_nonneg (sub_nonneg.mpr X.reg.links.gamma_lo) X.reg.links.t_pos.le
  have hh := ((X.Z_le_cap i).smul X.reg.links.t_pos.le).add (PosSemidef.one.smul hg)
  convert hh using 1
  rw [replacementNoise, X.reg.links.r_eq]
  module

/-- De Bruijn's identity along the actual original white-noise path. -/
theorem unitNoise_h0_hasDerivAt (Y : X.Atom → Space n) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v => h0 (mixtureDensity X.q Y ((physicalR link + v) • 1)))
      (fisher X.q Y ((physicalR link + u) • 1)).trace u := by
  let q : Letters.Entropy.Law X.Atom := ⟨X.q, X.hq.1, X.hq.2⟩
  have hd := HeatTransport.hasDerivAt_h0_affine q Y (X.unitNoise_posDef hu)
    (B := (1 : CovMatrix n)) isHermitian_one u
  have he (v : ℝ) : (physicalR link + u) • (1 : CovMatrix n) + (v - u) • 1 =
      (physicalR link + v) • 1 := by module
  simpa only [he, Matrix.mul_one] using hd

/-- De Bruijn's identity along the Gaussian replacement path. -/
theorem replacement_h0_hasDerivAt (i : V) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v => h0 (mixtureDensity X.q (X.A i)
      (replacementNoise (physicalR link) (physicalT link) (X.Z i) v)))
      (fisher X.q (X.A i)
        (replacementNoise (physicalR link) (physicalT link) (X.Z i) u)).trace u := by
  let q : Letters.Entropy.Law X.Atom := ⟨X.q, X.hq.1, X.hq.2⟩
  have hd := HeatTransport.hasDerivAt_h0_affine q (X.A i) (X.replacementNoise_posDef i hu)
    (B := (1 : CovMatrix n)) isHermitian_one u
  have he (v : ℝ) : replacementNoise (physicalR link) (physicalT link) (X.Z i) u +
      (v - u) • 1 = replacementNoise (physicalR link) (physicalT link) (X.Z i) v := by
    simp only [replacementNoise]
    module
  simpa only [he, Matrix.mul_one] using hd

/-- De Bruijn's identity along the decreasing-noise segment. -/
theorem segment_h0_hasDerivAt (i : V) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun v => h0 (mixtureDensity X.q (X.A i)
      (segmentNoise (physicalR link) (physicalT link) (X.Z i) v)))
      ((fisher X.q (X.A i) (segmentNoise (physicalR link) (physicalT link) (X.Z i) x)) *
        (replacementNoise (physicalR link) (physicalT link) (X.Z i)
          ((1 / 100) * physicalT link) - 1)).trace x := by
  let q : Letters.Entropy.Law X.Atom := ⟨X.q, X.hq.1, X.hq.2⟩
  have hd := HeatTransport.hasDerivAt_h0_affine q (X.A i) (X.segmentNoise_posDef i hx)
    (X.segment_velocity_isHermitian i) x
  have he (v : ℝ) : segmentNoise (physicalR link) (physicalT link) (X.Z i) x +
      (v - x) • (replacementNoise (physicalR link) (physicalT link) (X.Z i)
        ((1 / 100) * physicalT link) - 1) =
      segmentNoise (physicalR link) (physicalT link) (X.Z i) v := by
    simp only [segmentNoise]
    module
  simpa only [he] using hd

theorem V_hasDerivAt (i : V) (α β : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (X.vertex i α β).V
      ((fisher X.q (fun ω => X.A i ω + Real.sqrt (physicalT link) • X.L i ω)
        ((physicalR link + u) • 1)).trace -
        (((physicalR link + u) • 1 + X.C i + physicalT link • X.Z i)⁻¹).trace) u :=
  hasDerivAt_localVertex_V X.q (X.A i) (X.B i) (X.L i) (physicalR link) (physicalT link)
    α β (X.Z i) (X.w i) u X.hq.1 (X.replacementNoise_posDef i hu)
    (X.unitNoise_h0_hasDerivAt _ hu)

theorem U_hasDerivAt (i : V) (α β : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (X.vertex i α β).U ((X.vertex i α β).j u) u :=
  hasDerivAt_localVertex_U X.q (X.A i) (X.B i) (X.L i) (physicalR link) (physicalT link)
    α β (X.Z i) (X.w i) u X.hq.1 (X.replacementNoise_posDef i hu)
    (X.replacement_h0_hasDerivAt i hu)

theorem P_hasDerivAt (i : V) (α β : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (X.vertex i α β).P
      ((fisher X.q (X.A i) (segmentNoise (physicalR link) (physicalT link) (X.Z i) x) -
        (segmentNoise (physicalR link) (physicalT link) (X.Z i) x + X.C i)⁻¹) *
        (replacementNoise (physicalR link) (physicalT link) (X.Z i)
          ((1 / 100) * physicalT link) - 1)).trace x :=
  hasDerivAt_localVertex_P X.q (X.A i) (X.B i) (X.L i) (physicalR link) (physicalT link)
    α β (X.Z i) (X.w i) x X.hq.1 (X.segmentNoise_posDef i hx)
    (X.segment_h0_hasDerivAt i hx)

private theorem mean_add {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (A B : Ω → Space n) :
    mean p (fun ω => A ω + B ω) = mean p A + mean p B := by
  ext i
  simp only [mean_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem original_signal_centered (i : V) :
    mean X.q (fun ω => X.A i ω + Real.sqrt (physicalT link) • X.L i ω) = 0 := by
  rw [mean_add, mean_smul, X.A_centered i, Split.L_centered X i, smul_zero, add_zero]

theorem V_score_posSemidef (i : V) {u : ℝ} (hu : 0 ≤ u) :
    let P := ((physicalR link + u) • 1 + X.C i + physicalT link • X.Z i)⁻¹
    (fisher X.q (fun ω => X.A i ω + Real.sqrt (physicalT link) • X.L i ω)
      ((physicalR link + u) • 1) - 2 • P +
      P * (covariance X.q (fun ω => X.A i ω + Real.sqrt (physicalT link) • X.L i ω) +
        (physicalR link + u) • 1) * P).PosSemidef := by
  let Y := fun ω => X.A i ω + Real.sqrt (physicalT link) • X.L i ω
  have hH := X.unitNoise_posDef hu
  apply fisher_residual_posSemidef X.q Y ((physicalR link + u) • 1) hH X.hq.1 X.hq.2
    (crossIntegrable_score Y hH X.hq.1 X.hq.2)
    (crossIntegrable_score_coordinates Y hH X.hq.1 X.hq.2)
    (crossIntegrable_coordinates Y hH X.hq.1 X.hq.2)
  · intro j k
    simpa only [Matrix.one_apply, eq_comm] using
      mixture_integral_score_mul_coordinate Y hH X.hq.1 X.hq.2 j k
  · intro j k
    simpa only [mul_assoc, Matrix.add_apply] using
      mixtureDensity_second_moment Y hH X.hq.2 (X.original_signal_centered i) j k
  · exact (X.replacementReference_posDef i hu).isHermitian.inv

/-- The original physical heat path has the lower derivative estimate used
when choosing the replacement noise level. -/
theorem Vlower {Ccross : ℝ} (hCcross : 0 ≤ Ccross) (hcross : X.Cross Ccross)
    (i : V) (α β : ℝ) :
    ∀ u ∈ Ioo (0 : ℝ) ((1 / 100) * physicalT link),
      -((8 + 2 * Ccross) * ε * X.Fstar i) ≤ deriv (X.vertex i α β).V u := by
  intro u hu
  have hs : 1 / 2 ≤ physicalR link + u := by linarith [X.reg.r_lo, hu.1]
  have hbudget : physicalT link * X.B₀ i ≤ ε * X.Fstar i := by
    calc
      _ ≤ ε * X.B₀ i := mul_le_mul_of_nonneg_right X.reg.t_eps (X.B₀_nonneg i)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((X.B₀_le_F i).trans (X.F_le_Fstar i)) X.reg.eps_pos.le
  have h := localVertex_V_deriv_lower X.q (X.A i) (X.B i) (X.L i)
    (physicalR link) (physicalT link) α β (X.Z i) (X.w i) u
    X.reg.links.t_pos.le (X.reg.t_small.trans (by norm_num)) X.reg.eps_pos.le
    (X.Fstar_nonneg i) (by norm_num : (0 : ℝ) ≤ 2) hCcross
    (X.A_centered i) (Split.L_centered X i)
    (X.replacementReference_posDef i hu.1.le) (X.replacementReference_floor i hu.1.le)
    (X.V_score_posSemidef i hu.1.le) (spectralCap_le _ (X.hH i)) (X.cross_tail i)
    hbudget (X.cross_squared_precision hcross i hs) (X.unitNoise_h0_hasDerivAt _ hu.1.le)
  simpa only [vertex, show (4 : ℝ) * 2 = 8 by norm_num] using h

/-- The final physical segment satisfies the capped Gaussian-reference bound
with the absolute constant `11/5`. -/
theorem segment (i : V) (α β : ℝ) :
    ∀ x ∈ Ioo (0 : ℝ) 1, ∃ J : ℝ, 0 ≤ J ∧
      deriv (X.vertex i α β).P x ≤ -(33 / 100) * physicalT link * J ∧
      (X.vertex i α β).e ≤ (11 / 5) * (J + (X.vertex i α β).w) := by
  have htail : (X.C i - spectralCap (1 / 10) (X.hC i)).trace ≤ X.w i := by
    rw [trace_sub_spectralCap]
    apply spectralExcess_mono _ (X.hC i) ((X.hC i).add (X.hS i))
    simpa only [add_sub_cancel_left] using X.hS i
  exact localVertex_segment (X.A i) (X.B i) (X.L i) (physicalR link) (physicalT link)
    α β (X.w i) (X.Z i) (spectralCap (1 / 10) (X.hC i)) X.hq.1 X.hq.2 (X.A_centered i)
    X.reg.links.t_pos.le (spectralCap_posSemidef (by norm_num) (X.hC i))
    (spectralCap_le_identity _ (X.hC i)) (spectralCap_le _ (X.hC i)) htail
    (fun x hx => X.segmentNoise_floor i hx) (X.segment_slope i)
    (fun x hx => (X.P_hasDerivAt i α β hx).continuousAt.continuousWithinAt)
    (fun x hx => X.P_hasDerivAt i α β (Ioo_subset_Icc_self hx))

end Networks.Heat.Experiment
