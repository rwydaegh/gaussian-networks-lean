import Networks.HeatVertex
import Networks.HeatFlowIntegrable
import Networks.HeatDensityEntropy
import Networks.HeatTransport
import Networks.HeatCrossResolvent

/-! The segment estimate for the actual finite-mixture heat vertex. -/

noncomputable section

namespace Networks.HeatFlow

open Letters.Channel Matrix MeasureTheory Heat Set
open scoped BigOperators Matrix.Norms.L2Operator

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {p : Ω → ℝ}

/-- The matching Gaussian minimizes relative entropy over centered Gaussian
references. This is the matrix log-determinant tangent inequality. -/
theorem matched_reference_KL_le (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hX : mean p X = 0)
    {H B : CovMatrix n} (hH : H.PosDef) (hB : B.PosDef) :
    densityKL (mixtureDensity p X H) (gaussianDensity (H + covariance p X)) ≤
      densityKL (mixtureDensity p X H) (gaussianDensity B) := by
  let K := H + covariance p X
  have hK : K.PosDef := hH.add_posSemidef (covariance_posSemidef p X hp)
  have heK := heat_reference X hH hK hp hp1 hX
  have heB := heat_reference X hH hB hp hp1 hX
  have htan := Lupin.logDet_tangent hK.inv hB.inv
  have hi : K⁻¹⁻¹ = K := nonsing_inv_nonsing_inv K hK.det_pos.ne'.isUnit
  simp only [hi, det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv,
    trace_mul_comm K B⁻¹] at htan
  have hBB : (B⁻¹ * B).trace = (n : ℝ) := by
    rw [nonsing_inv_mul _ hB.det_pos.ne'.isUnit, trace_one, Fintype.card_fin]
  have hcov : covariance p X + H = K := add_comm _ _
  rw [hcov, sub_self, Matrix.mul_zero, trace_zero, add_zero] at heK
  rw [hcov, mul_sub, trace_sub, hBB] at heB
  simp only [Fintype.card_fin] at htan
  linarith

/-- Integration by parts gives positivity of the actual matching Fisher
excess, with all integrability supplied by the finite-mixture envelope. -/
theorem matching_fisher_posSemidef (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hX : mean p X = 0)
    {H : CovMatrix n} (hH : H.PosDef) :
    (fisher p X H - (H + covariance p X)⁻¹).PosSemidef := by
  apply fisher_cramerRao p X H hH hp hp1
    (crossIntegrable_score X hH hp hp1)
    (crossIntegrable_score_coordinates X hH hp hp1)
    (crossIntegrable_coordinates X hH hp hp1)
  · intro i j
    simpa only [Matrix.one_apply, eq_comm] using
      mixture_integral_score_mul_coordinate X hH hp hp1 i j
  · exact hH.add_posSemidef (covariance_posSemidef p X hp)
  · intro i j
    simpa only [mul_assoc, Matrix.add_apply, add_comm] using
      mixtureDensity_second_moment X hH hp1 hX i j

/-- A capped covariance controls the matching divergence by the matching
Fisher excess and the covariance tail. -/
theorem capped_relative_entropy_le (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hX : mean p X = 0)
    {H Cb : CovMatrix n} {w M : ℝ}
    (hH : H.PosDef) (hCb : Cb.PosSemidef)
    (horder : (covariance p X - Cb).PosSemidef)
    (hfloor : (H - (1 / 2 : ℝ) • (1 : CovMatrix n)).PosSemidef)
    (htail : (covariance p X - Cb).trace ≤ w)
    (hnorm : ‖H + Cb‖ ≤ M) :
    densityKL (mixtureDensity p X H) (gaussianDensity (H + covariance p X)) ≤
      M / 2 * (relativeFisher p X H (H + covariance p X) + 4 * w) := by
  have hB := hH.add_posSemidef hCb
  have hK := hH.add_posSemidef (covariance_posSemidef p X hp)
  have hgg := crossIntegrable_score X hH hp hp1
  have hgy := crossIntegrable_score_coordinates X hH hp hp1
  have hyy := crossIntegrable_coordinates X hH hp hp1
  have hibp : ∀ i j, (∫ y, mixtureDensity p X H y * score p X H y i * y j) =
      (1 : CovMatrix n) i j := by
    intro i j
    simpa only [Matrix.one_apply, eq_comm] using
      mixture_integral_score_mul_coordinate X hH hp hp1 i j
  have hcov : ∀ i j, (∫ y, mixtureDensity p X H y * y i * y j) =
      (H + covariance p X) i j := by
    intro i j
    simpa only [mul_assoc, Matrix.add_apply, add_comm] using
      mixtureDensity_second_moment X hH hp1 hX i j
  have hBK : (H + covariance p X - (H + Cb)).PosSemidef := by
    convert horder using 1; abel
  have hlow : (H + Cb - (1 / 2 : ℝ) • (1 : CovMatrix n)).PosSemidef := by
    convert hfloor.add hCb using 1; abel
  have htail' : (H + covariance p X - (H + Cb)).trace ≤ w := by
    convert htail using 1; congr 1; abel
  have henergy := capped_score_energy_le p X H hgg hgy hyy hibp hcov
    hB hK hBK hlow htail'
  have henergy0 : 0 ≤ ∫ y, mixtureDensity p X H y *
      ∑ i, (score p X H y i - ((H + Cb)⁻¹ *ᵥ coordinates y) i)^2 := by
    apply integral_nonneg
    intro y
    exact mul_nonneg (mixtureDensity_pos X hH hp hp1 y).le
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hLS := HeatTransport.gaussianLogSobolev X hH hB hp hp1
  change densityKL (mixtureDensity p X H) (gaussianDensity (H + Cb)) ≤
    ‖H + Cb‖ / 2 * (∫ y, mixtureDensity p X H y *
      ∑ i, (score p X H y i - ((H + Cb)⁻¹ *ᵥ coordinates y) i)^2) at hLS
  calc
    _ ≤ densityKL (mixtureDensity p X H) (gaussianDensity (H + Cb)) :=
      matched_reference_KL_le X hp hp1 hX hH hB
    _ ≤ _ := hLS
    _ ≤ M / 2 * (∫ y, mixtureDensity p X H y *
        ∑ i, (score p X H y i - ((H + Cb)⁻¹ *ᵥ coordinates y) i)^2) :=
      mul_le_mul_of_nonneg_right (by linarith) henergy0
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by nlinarith [norm_nonneg (H + Cb)])

end Networks.HeatFlow

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory HeatFlow Set
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {p : Ω → ℝ}

/-- The entropy loss at unit noise is bounded by the matching loss at any
point of the decreasing-noise segment. -/
theorem localVertex_eLoss_le_matching (A B L : Ω → Space n)
    (r t α β w : ℝ) (Z : CovMatrix n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hA : mean p A = 0)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, (segmentNoise r t Z x).PosDef)
    (hc : ContinuousOn (localVertex p A B L r t α β Z w).P (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (localVertex p A B L r t α β Z w).P
        (((fisher p A (segmentNoise r t Z x) -
          (segmentNoise r t Z x + covariance p A)⁻¹) *
          (replacementNoise r t Z ((1 / 100) * t) - 1)).trace) x)
    (hs : ∀ x ∈ Ioo (0 : ℝ) 1,
      (((fisher p A (segmentNoise r t Z x) -
        (segmentNoise r t Z x + covariance p A)⁻¹) *
        (replacementNoise r t Z ((1 / 100) * t) - 1)).trace) ≤ 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    eLoss p A ≤ densityKL (mixtureDensity p A (segmentNoise r t Z x))
      (gaussianDensity (segmentNoise r t Z x + covariance p A)) := by
  let v := localVertex p A B L r t α β Z w
  have hanti : AntitoneOn v.P (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hc
    · intro u hu
      rw [interior_Icc] at hu
      exact (hd u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hd u hu).deriv]
      exact hs u hu
  have hPx := hanti (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) hx hx.1
  have hKx := (hH x hx).add_posSemidef (covariance_posSemidef p A hp)
  have heX := heat_reference A (hH x hx) hKx hp hp1 hA
  have he0 := heat_reference A (H := (1 : CovMatrix n)) PosDef.one
    (PosDef.one.add_posSemidef (covariance_posSemidef p A hp)) hp hp1 hA
  rw [add_comm (covariance p A) (segmentNoise r t Z x), sub_self,
    Matrix.mul_zero, trace_zero, add_zero] at heX
  rw [add_comm (covariance p A) (1 : CovMatrix n), sub_self,
    Matrix.mul_zero, trace_zero, add_zero] at he0
  change h0 (mixtureDensity p A (segmentNoise r t Z x)) -
    Real.log (segmentNoise r t Z x + covariance p A).det ≤
    h0 (mixtureDensity p A (segmentNoise r t Z 0)) -
    Real.log (segmentNoise r t Z 0 + covariance p A).det at hPx
  simp only [segmentNoise, zero_smul, add_zero] at hPx
  change h0 (mixtureDensity p A (segmentNoise r t Z x)) -
    Real.log (segmentNoise r t Z x + covariance p A).det ≤
    h0 (mixtureDensity p A 1) - Real.log (1 + covariance p A).det at hPx
  unfold eLoss
  linarith

/-- The actual local heat vertex satisfies the segment bound with the
absolute constant `11/5`. The remaining analytic hypotheses are precisely
continuity of the entropy path and its de Bruijn derivative formula. -/
theorem localVertex_segment (A B L : Ω → Space n)
    (r t α β w : ℝ) (Z Cb : CovMatrix n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hA : mean p A = 0)
    (ht : 0 ≤ t) (hCb : Cb.PosSemidef)
    (hcap : ((1 / 10 : ℝ) • (1 : CovMatrix n) - Cb).PosSemidef)
    (horder : (covariance p A - Cb).PosSemidef)
    (htail : (covariance p A - Cb).trace ≤ w)
    (hfloor : ∀ x ∈ Icc (0 : ℝ) 1,
      (segmentNoise r t Z x - (1 / 2 : ℝ) • (1 : CovMatrix n)).PosSemidef)
    (hslope : ((-(33 / 100 : ℝ) * t) • (1 : CovMatrix n) -
      (replacementNoise r t Z ((1 / 100) * t) - 1)).PosSemidef)
    (hc : ContinuousOn (localVertex p A B L r t α β Z w).P (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (localVertex p A B L r t α β Z w).P
        (((fisher p A (segmentNoise r t Z x) -
          (segmentNoise r t Z x + covariance p A)⁻¹) *
          (replacementNoise r t Z ((1 / 100) * t) - 1)).trace) x) :
    ∀ x ∈ Ioo (0 : ℝ) 1, ∃ J : ℝ, 0 ≤ J ∧
      deriv (localVertex p A B L r t α β Z w).P x ≤ -(33 / 100) * t * J ∧
      (localVertex p A B L r t α β Z w).e ≤
        (11 / 5) * (J + (localVertex p A B L r t α β Z w).w) := by
  have hH (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      (segmentNoise r t Z x).PosDef := by
    have hh : ((1 / 2 : ℝ) • (1 : CovMatrix n)).PosDef :=
      PosDef.one.smul (by norm_num)
    convert hh.add_posSemidef (hfloor x hx) using 1
    abel
  have hcr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :=
    matching_fisher_posSemidef A hp hp1 hA (hH x hx)
  have htrace (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :=
    relativeFisher_segment_trace_bound p A (segmentNoise r t Z x)
      (hcr x (Ioo_subset_Icc_self hx)) hslope
  have hj0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      0 ≤ relativeFisher p A (segmentNoise r t Z x)
        (segmentNoise r t Z x + covariance p A) :=
    relativeFisher_nonneg p A (segmentNoise r t Z x) (hcr x hx)
  have hs (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (((fisher p A (segmentNoise r t Z x) -
        (segmentNoise r t Z x + covariance p A)⁻¹) *
        (replacementNoise r t Z ((1 / 100) * t) - 1)).trace) ≤ 0 := by
    exact (htrace x hx).trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht)
      (hj0 x (Ioo_subset_Icc_self hx)))
  have hNupper : (-(replacementNoise r t Z ((1 / 100) * t) - 1)).PosSemidef := by
    have hz : (((33 / 100 : ℝ) * t) • (1 : CovMatrix n)).PosSemidef :=
      PosSemidef.one.smul (by positivity)
    convert hslope.add hz using 1
    module
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  refine ⟨relativeFisher p A (segmentNoise r t Z x)
    (segmentNoise r t Z x + covariance p A), hj0 x hx', ?_, ?_⟩
  · rw [(hd x hx).deriv]
    exact htrace x hx
  · have hupper : segmentNoise r t Z x ≤ (1 : CovMatrix n) := by
      apply Matrix.le_iff.mpr
      convert hNupper.smul hx'.1 using 1
      simp only [segmentNoise, smul_neg]
      module
    have hnorm : ‖segmentNoise r t Z x + Cb‖ ≤ (11 / 10 : ℝ) := by
      apply cross_opNorm_le_of_psd_le_smul_one (by norm_num)
        ((hH x hx').posSemidef.add hCb)
      calc
        _ ≤ (1 : CovMatrix n) + (1 / 10 : ℝ) • 1 :=
          add_le_add hupper (Matrix.le_iff.mpr hcap)
        _ = _ := by module
    have he := localVertex_eLoss_le_matching A B L r t α β w Z hp hp1 hA hH hc hd hs hx'
    have hKL := capped_relative_entropy_le A hp hp1 hA (hH x hx') hCb
      horder (hfloor x hx') htail hnorm
    change eLoss p A ≤ (11 / 5) *
      (relativeFisher p A (segmentNoise r t Z x)
        (segmentNoise r t Z x + covariance p A) + w)
    have hj := hj0 x hx'
    linarith

end Networks.Heat
