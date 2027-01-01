import Networks.NoisyScoreSignal

noncomputable section

namespace Networks.NoisyScore

open MeasureTheory ProbabilityTheory Matrix NoisyGaussian
open Letters.Channel (Space)
open Capacity.NoiseComparison (densityMeasure differentialEntropy entropy_density gaussian_density)
open scoped ENNReal

variable {m n k l : ℕ} (C : CutExperiment m n k l)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem additive_moments (P : Measure (Space m)) [IsProbabilityMeasure P]
    {F : Space m → Space n} (hF : Measurable F) {f g : Space n → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfp : ∀ z, 0 < f z) (hgp : ∀ z, 0 < g z)
    (hY₁ : (P.prod (densityMeasure f)).map (fun p => F p.1 + p.2) = densityMeasure g)
    (hfi : Integrable (fun z => Real.log (f z)) (densityMeasure f))
    (hgi : Integrable (fun z => Real.log (g z)) (densityMeasure g))
    {Z : Ω → Space n} (hZ : MeasurePreserving Z μ (densityMeasure f))
    {X : Ω → Space m}
    (hY : MeasurePreserving (fun w => F (X w) + Z w) μ (densityMeasure g)) :
    let T := fun w => additiveScore P F f (X w) (F (X w) + Z w)
    Integrable T μ ∧ (∫ w, T w ∂μ) =
      differentialEntropy (densityMeasure g) - differentialEntropy (densityMeasure f) := by
  intro T
  let Y : Ω → Space n := fun w => F (X w) + Z w
  have hae : ∀ᵐ w ∂μ, additiveDensity P F f (Y w) = ENNReal.ofReal (g (Y w)) := by
    have hh : ∀ᵐ y ∂densityMeasure g, additiveDensity P F f y = ENNReal.ofReal (g y) :=
      (withDensity_absolutelyContinuous _ _).ae_le (additiveDensity_ae P hF hf hg hY₁)
    exact hY.quasiMeasurePreserving.ae hh
  have he : T =ᵐ[μ] (fun z => Real.log (f z)) ∘ Z - (fun z => Real.log (g z)) ∘ (fun w => F (X w) + Z w) := by
    filter_upwards [hae] with w hw
    change Real.log (f (F (X w) + Z w - F (X w)) / (additiveDensity P F f (Y w)).toReal) =
      Real.log (f (Z w)) - Real.log (g (Y w))
    rw [hw, add_sub_cancel_left, ENNReal.toReal_ofReal (hgp _).le,
      Real.log_div (hfp _).ne' (hgp _).ne']
  have hi := hZ.hasLaw.integrable_comp hfi
  have hj := hY.hasLaw.integrable_comp hgi
  refine ⟨(hi.sub hj).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub' hi hj,
    hZ.hasLaw.integral_comp hf.log.aestronglyMeasurable,
    hY.hasLaw.integral_comp hg.log.aestronglyMeasurable]
  rw [entropy_density hg hgp, entropy_density hf hfp, integral_neg, integral_neg]
  ring

set_option maxHeartbeats 350000 in
/-- The score is evaluated on the transmitted input and the actual channel
output. Its expectation is the signal conditional information in nats. -/
theorem signalScore_moments {X : Ω → Space m} {Z : Ω → Space n}
    (hXZ : MeasurePreserving (fun w => (X w, Z w)) μ
      ((multivariateGaussian 0 1).prod (multivariateGaussian 0 (noiseCov C.quantized)))) :
    let T := fun w => signalScore C (X w) (C.crossing.toEuclideanLin (X w) + Z w)
    Integrable T μ ∧ (∫ w, T w ∂μ) = C.signalInfo.toReal := by
  intro T
  let D := noiseCov C.quantized
  let B := C.crossing
  let A := D + B * Bᵀ
  let f := noiseDensity C.quantized
  let P := multivariateGaussian (0 : Space m) 1
  let F : Space m → Space n := B.toEuclideanLin
  let Y : Ω → Space n := fun w => F (X w) + Z w
  have hF : Measurable F := B.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hD : D.PosDef := noiseCov_posDef C.quantized
  have hA : A.PosDef := by
    apply hD.add_posSemidef
    simpa only [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.one (R := ℝ) (n := Fin m)).mul_mul_conjTranspose_same B
  obtain ⟨hf, hfp, _, hl, hfi⟩ := noiseDensity_spec C.quantized
  obtain ⟨g, hg, hgp, hgl, hlog⟩ := gaussian_density hA
  have hgi := gaussian_log_integrable hlog
  have hZ : MeasurePreserving Z μ (multivariateGaussian 0 D) :=
    (show MeasurePreserving Prod.snd (P.prod (multivariateGaussian 0 D)) (multivariateGaussian 0 D) from measurePreserving_snd).comp hXZ
  have hY₀ : (P.prod (multivariateGaussian 0 D)).map (fun p => F p.1 + p.2) =
      multivariateGaussian 0 A := by
    simpa only [Matrix.mul_one] using gaussian_add B PosSemidef.one hD.posSemidef
  have hY : MeasurePreserving Y μ (multivariateGaussian 0 A) := by
    have hp := (show MeasurePreserving (fun p : Space m × Space n => F p.1 + p.2)
      (P.prod (multivariateGaussian 0 D)) (multivariateGaussian 0 A) from
      ⟨(hF.comp measurable_fst).add measurable_snd, hY₀⟩).comp hXZ
    simp only [Function.comp_def] at hp
    exact hp
  have hY₁ : (P.prod (densityMeasure f)).map (fun p => F p.1 + p.2) = densityMeasure g := by
    rw [← hgl, ← show multivariateGaussian 0 D = densityMeasure f from hl]
    exact hY₀
  have hz : MeasurePreserving Z μ (densityMeasure f) := by
    rw [← show multivariateGaussian 0 D = densityMeasure f from hl]
    exact hZ
  have hy : MeasurePreserving Y μ (densityMeasure g) := by rw [← hgl]; exact hY
  rw [hl] at hfi
  rw [hgl] at hgi
  have hm := additive_moments P hF hf hg hfp hgp hY₁ hfi hgi hz (X := X) hy
  refine ⟨hm.1, hm.2.trans ?_⟩
  have hs : C.signalInfo.toReal / Real.log 2 =
      (differentialEntropy (multivariateGaussian 0 A) -
        differentialEntropy (multivariateGaussian 0 D)) / Real.log 2 := C.signalInfo_value.2
  have hs' := (div_left_inj₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp hs
  rw [hs', hgl, show multivariateGaussian 0 D = densityMeasure f from hl]

end Networks.NoisyScore
