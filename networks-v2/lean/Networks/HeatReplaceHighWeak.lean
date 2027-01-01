import Networks.HeatReplaceHighFinal
import Networks.HeatReplaceTransport

/-! Projected signal energy from a weak observation and conditional Gaussian transport. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix
open scoped ENNReal Matrix.Norms.L2Operator

variable {U : Type*} {J : Type} [MeasurableSpace U] [MeasurableSpace J]
variable [Fintype J] [MeasurableSingletonClass J] {n : ℕ}
local notation "E" => Space n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "γ" => stdGaussian E

/-- The expected squared norm of the weak observation projected onto the selected
label-dependent directions includes exactly one unit of fresh noise per direction. -/
theorem projected_secondMoment_fresh_gaussian
    (μ : Measure U) [IsProbabilityMeasure μ] {a : U → J} {L : U → E}
    (ha : Measurable a) (hL : Measurable L) (hL₂ : MemLp L 2 μ) (P : J → Mat)
    (hP : ∀ j, (P j).IsHermitian) (hP₂ : ∀ j, P j * P j = P j)
    {v : ℝ} (hv : 0 ≤ v) :
    secondMoment (μ.prod γ) (fun w => (P (a w.1)).toEuclideanLin (Real.sqrt v • L w.1 + w.2)) =
      v * secondMoment μ (fun w => (P (a w)).toEuclideanLin (L w)) + ∫ j, (P j).trace ∂μ.map a := by
  let Q : U → E →L[ℝ] E := fun w => (P (a w)).toEuclideanLin.toContinuousLinearMap
  have hL₂' : MemLp (fun w : U × E => Q w.1 (L w.1)) 2 (μ.prod γ) :=
    memLp_projected P hP hP₂ (ha.comp measurable_fst) (hL.comp measurable_fst) (hL₂.comp_fst γ)
  have hγ : MemLp (id : E → E) 2 γ := IsGaussian.memLp_two_id
  have hG₂ : MemLp (fun w : U × E => Q w.1 w.2) 2 (μ.prod γ) :=
    memLp_projected P hP hP₂ (ha.comp measurable_fst) measurable_snd (hγ.comp_snd μ)
  have h := projected_secondMoment_fresh_add (μ := μ) (ν := γ) Q L id (fun w => (P (a w)).trace)
    hL₂' hG₂ IsGaussian.integrable_id integral_id_stdGaussian (ae_of_all _ fun w =>
      stdGaussian_projection_secondMoment (P (a w)) (hP (a w)) (hP₂ (a w))) hv
  change secondMoment (μ.prod γ) (fun w => Q w.1 (Real.sqrt v • L w.1 + w.2)) = _ at h
  change secondMoment (μ.prod γ) (fun w => Q w.1 (Real.sqrt v • L w.1 + w.2)) = _
  rw [h]
  unfold secondMoment
  have hfst := integral_fun_fst (μ := μ) (ν := γ) (fun w => ‖Q w (L w)‖ ^ 2)
  rw [probReal_univ, one_smul] at hfst
  rw [hfst, integral_map ha.aemeasurable (measurable_of_finite (fun j => (P j).trace)).aestronglyMeasurable]
  rfl

/-- Conditional transport before applying a finite family of orthogonal projections. -/
theorem projected_signal_le_of_gaussian_kl
    (μ : Measure U) [IsProbabilityMeasure μ] {a : U → J} {x : U → E}
    (ha : Measurable a) (hx : Measurable x) (hx₂ : MemLp x 2 μ) (P : J → Mat)
    (hP : ∀ j, (P j).IsHermitian) (hP₂ : ∀ j, P j * P j = P j)
    {H : Mat} (hH : H.PosDef) (hH₂ : ((2 : ℝ) • 1 - H).PosSemidef)
    {K : ℝ} (hK : 0 ≤ K)
    (hKL : klDiv (μ.map (fun w => (a w, x w))) ((μ.map a).prod (multivariateGaussian 0 H)) ≤
      ENNReal.ofReal K) :
    secondMoment μ (fun w => (P (a w)).toEuclideanLin (x w)) ≤
      4 * ‖H‖ * K + 4 * ∫ j, (P j).trace ∂μ.map a := by
  obtain ⟨post, hpost, hη, hfst, hprod, hcost⟩ := gaussian_transport_extend μ ha hx hH
  let η := μ ⊗ₘ post.comap (fun w => (a w, x w)) (ha.prodMk hx)
  let ν := multivariateGaussian (0 : E) H
  let Q : U × E → E →L[ℝ] E := fun w => (P (a w.1)).toEuclideanLin.toContinuousLinearMap
  let : IsProbabilityMeasure η := hη
  have hlabel : η.map (a ∘ Prod.fst) = μ.map a := by
    rw [← Measure.map_map ha measurable_fst, hfst]
  have ha' : Measurable (a ∘ (Prod.fst : U × E → U)) := ha.comp measurable_fst
  have hprod' : η.map (fun w => ((a ∘ Prod.fst) w, w.2)) = (η.map (a ∘ Prod.fst)).prod ν := by
    rw [hlabel]
    exact hprod
  have hsnd : η.map Prod.snd = ν := map_right_of_joint_prod ha' measurable_snd hprod
  have hx₂' : MemLp (fun w : U × E => x w.1) 2 η :=
    hx₂.comp_measurePreserving ⟨measurable_fst, hfst⟩
  have hg₂ : MemLp (id : E → E) 2 ν := IsGaussian.memLp_two_id
  have hg₂' : MemLp (fun w : U × E => w.2) 2 η :=
    hg₂.comp_measurePreserving ⟨measurable_snd, hsnd⟩
  have hdiff : MemLp (fun w : U × E => x w.1 - w.2) 2 η := hx₂'.sub hg₂'
  have hdiffInt := (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  have hcost' : secondMoment η (fun w => x w.1 - w.2) ≤ 2 * ‖H‖ * K := by
    unfold secondMoment
    have he := hcost.trans (mul_le_mul_right hKL (ENNReal.ofReal (2 * ‖H‖)))
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖H‖),
      ← ofReal_integral_eq_lintegral_ofReal hdiffInt (ae_of_all _ fun _ => sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
    exact he
  have hQ (w : U × E) (y : E) : ‖Q w y‖ ≤ ‖y‖ :=
    matrix_projection_norm_le (hP (a w.1)) (hP₂ (a w.1)) y
  have hXproj : MemLp (fun w : U × E => Q w (x w.1)) 2 η :=
    memLp_projected P hP hP₂ ha' (hx.comp measurable_fst) hx₂'
  have hGproj : MemLp (fun w : U × E => Q w w.2) 2 η :=
    memLp_projected P hP hP₂ ha' measurable_snd hg₂'
  have hm := projected_secondMoment_le Q (fun w => x w.1) Prod.snd (ae_of_all _ hQ) hXproj hdiff hGproj
  have hG := projected_secondMoment_gaussian_le P hP hP₂ ha' measurable_snd hH.posSemidef hH₂ hprod'
  rw [hlabel] at hG
  change secondMoment η (fun w => (P (a w.1)).toEuclideanLin w.2) ≤
    2 * ∫ j, (P j).trace ∂μ.map a at hG
  have he : secondMoment η (fun w => Q w (x w.1)) =
      secondMoment μ (fun w => (P (a w)).toEuclideanLin (x w)) := by
    unfold secondMoment
    have hmeas := ((measurable_projected P ha hx).norm.pow_const 2).aestronglyMeasurable
      (μ := η.map Prod.fst)
    have h₂ := integral_map (μ := η) measurable_fst.aemeasurable hmeas
    rw [hfst] at h₂
    exact h₂.symm
  rw [he] at hm
  change secondMoment μ (fun w => (P (a w)).toEuclideanLin (x w)) ≤
    2 * secondMoment η (fun w => x w.1 - w.2) +
      2 * secondMoment η (fun w => (P (a w.1)).toEuclideanLin w.2) at hm
  linarith only [hm, hcost', hG]

set_option maxHeartbeats 800000 in
/-- A weak Gaussian observation controls the energy of the projected signal.
The label may come from the signal or from an independent experiment. -/
theorem projected_signal_le_of_fresh_gaussian_kl
    (μ : Measure U) [IsProbabilityMeasure μ] {a : U → J} {L : U → E}
    (ha : Measurable a) (hL : Measurable L) (hL₂ : MemLp L 2 μ) (P : J → Mat)
    (hP : ∀ j, (P j).IsHermitian) (hP₂ : ∀ j, P j * P j = P j)
    {v : ℝ} (hv : 0 ≤ v) {H : Mat} (hH : H.PosDef) (hH₂ : ((2 : ℝ) • 1 - H).PosSemidef)
    {K : ℝ} (hK : 0 ≤ K)
    (hKL : klDiv ((μ.prod γ).map (fun w => (a w.1, Real.sqrt v • L w.1 + w.2)))
      ((μ.map a).prod (multivariateGaussian 0 H)) ≤ ENNReal.ofReal K) :
    v * secondMoment μ (fun w => (P (a w)).toEuclideanLin (L w)) ≤
      4 * ‖H‖ * K + 3 * ∫ j, (P j).trace ∂μ.map a := by
  let x : U × E → E := fun w => Real.sqrt v • L w.1 + w.2
  have hx : Measurable x := ((hL.comp measurable_fst).const_smul (Real.sqrt v)).add measurable_snd
  have hγ : MemLp (id : E → E) 2 γ := IsGaussian.memLp_two_id
  have hx₂ : MemLp x 2 (μ.prod γ) := ((hL₂.comp_fst γ).const_smul (Real.sqrt v)).add (hγ.comp_snd μ)
  have ha' : Measurable (a ∘ (Prod.fst : U × E → U)) := ha.comp measurable_fst
  have hlabel : (μ.prod γ).map (a ∘ Prod.fst) = μ.map a := by
    rw [← Measure.map_map ha measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hKL' : klDiv ((μ.prod γ).map (fun w => ((a ∘ Prod.fst) w, x w)))
      (((μ.prod γ).map (a ∘ Prod.fst)).prod (multivariateGaussian 0 H)) ≤ ENNReal.ofReal K := by
    rw [hlabel]
    exact hKL
  have h := projected_signal_le_of_gaussian_kl (μ.prod γ) ha' hx hx₂ P hP hP₂ hH hH₂ hK hKL'
  rw [hlabel] at h
  have henergy := projected_secondMoment_fresh_gaussian μ ha hL hL₂ P hP hP₂ hv
  change secondMoment (μ.prod γ)
    (fun w => (P (a w.1)).toEuclideanLin (Real.sqrt v • L w.1 + w.2)) ≤
      4 * ‖H‖ * K + 4 * ∫ j, (P j).trace ∂μ.map a at h
  rw [henergy] at h
  linarith only [h]

end Networks.HeatReplace
