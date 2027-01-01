import Networks.NoisyGaussian
import Letters.ScoreTest
import Mathlib.MeasureTheory.Group.Measure

/-! Relative-entropy identities for Gaussian additive observations. -/

noncomputable section

namespace Networks.NoisyGaussian

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open Letters.Channel (Space)
open Letters.ScoreTest (info)
open Capacity.NoiseComparison (densityMeasure differentialEntropy entropy_density gaussian_density)
open scoped ENNReal RealInnerProductSpace

private theorem kl_of_densities {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SigmaFinite ν] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfp : ∀ x, 0 < f x) (hgp : ∀ x, 0 < g x)
    (hP : P = ν.withDensity (fun x => ENNReal.ofReal (f x)))
    (hQ : Q = ν.withDensity (fun x => ENNReal.ofReal (g x)))
    (hi : Integrable (fun x => Real.log (f x)) P)
    (hj : Integrable (fun x => Real.log (g x)) P) :
    klDiv P Q ≠ ∞ ∧ (klDiv P Q).toReal =
      (∫ x, Real.log (f x) ∂P) - ∫ x, Real.log (g x) ∂P := by
  have hac : P ≪ ν := hP ▸ withDensity_absolutelyContinuous _ _
  have hn : ∀ᵐ x ∂ν, ENNReal.ofReal (g x) ≠ 0 :=
    ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hgp x)).ne'
  have ha : P ≪ Q := hac.trans (hQ ▸
    withDensity_absolutelyContinuous' hg.ennreal_ofReal.aemeasurable hn)
  have he : llr P Q =ᵐ[P] fun x => Real.log (f x) - Real.log (g x) := by
    apply hac.ae_le
    have hν := Measure.rnDeriv_withDensity ν hf.ennreal_ofReal
    rw [← hP] at hν
    have hPQ := Measure.rnDeriv_withDensity_right P ν hg.ennreal_ofReal.aemeasurable hn
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
    rw [← hQ] at hPQ
    filter_upwards [hν, hPQ] with x hx hy
    change Real.log ((P.rnDeriv Q x).toReal) = _
    rw [hy, hx, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hgp x).le, ENNReal.toReal_ofReal (hfp x).le,
      Real.log_mul (inv_ne_zero (hgp x).ne') (hfp x).ne', Real.log_inv]
    ring
  refine ⟨klDiv_ne_top ha ((hi.sub hj).congr he.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq ha (by simp), integral_congr_ae he, integral_sub hi hj]

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem shifted_joint_density (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Ω → Space n} (hF : Measurable F) {f : Space n → ℝ} (hf : Measurable f) :
    ((P.prod (densityMeasure f)).map (fun p => (p.1, F p.1 + p.2))) =
      (P.prod volume).withDensity (fun p => ENNReal.ofReal (f (p.2 - F p.1))) := by
  let T : Ω × Space n → Ω × Space n := fun p => (p.1, F p.1 + p.2)
  let d : Ω × Space n → ℝ≥0∞ := fun p => ENNReal.ofReal (f (p.2 - F p.1))
  have hT : Measurable T := measurable_fst.prodMk ((hF.comp measurable_fst).add measurable_snd)
  have hd : Measurable d := (hf.comp (measurable_snd.sub (hF.comp measurable_fst))).ennreal_ofReal
  change (P.prod (densityMeasure f)).map T = (P.prod volume).withDensity d
  rw [densityMeasure, prod_withDensity_right hf.ennreal_ofReal]
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hm : Measurable (fun p : Ω × Space n => ENNReal.ofReal (f p.2)) :=
    hf.ennreal_ofReal.comp measurable_snd
  have hφT : Measurable (fun p => φ (T p)) := hφ.comp hT
  rw [lintegral_map hφ hT, lintegral_withDensity_eq_lintegral_mul _ hm hφT,
    lintegral_withDensity_eq_lintegral_mul _ hd hφ,
    lintegral_prod _ (hm.mul hφT).aemeasurable,
    lintegral_prod _ (hd.mul hφ).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards with x
  have hm' : Measurable (fun z : Space n => ENNReal.ofReal (f (z - F x)) * φ (x, z)) :=
    ((hf.comp (measurable_id.sub_const (F x))).ennreal_ofReal).mul
      (hφ.comp ((measurable_const (a := x)).prodMk measurable_id))
  have h := lintegral_map (μ := (volume : Measure (Space n))) (g := fun z => F x + z)
    hm' (measurable_const.add measurable_id)
  rw [map_add_left_eq_self volume (F x)] at h
  simpa only [Pi.mul_apply, T, d, add_sub_cancel_left] using h.symm

/-- The actual mutual information of an additive channel is the entropy
    of the output minus the entropy of its independent noise. -/
theorem info_additive (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Ω → Space n} (hF : Measurable F) {f g : Space n → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfp : ∀ z, 0 < f z) (hgp : ∀ z, 0 < g z)
    [IsProbabilityMeasure (densityMeasure f)]
    (hY : ((P.prod (densityMeasure f)).map (fun p => F p.1 + p.2)) = densityMeasure g)
    (hfi : Integrable (fun z => Real.log (f z)) (densityMeasure f))
    (hgi : Integrable (fun z => Real.log (g z)) (densityMeasure g)) :
    let I := info (P.prod (densityMeasure f)) Prod.fst (fun p => F p.1 + p.2)
    I ≠ ∞ ∧ I.toReal = differentialEntropy (densityMeasure g) -
      differentialEntropy (densityMeasure f) := by
  let Y : Ω × Space n → Space n := fun p => F p.1 + p.2
  let T : Ω × Space n → Ω × Space n := fun p => (p.1, Y p)
  let R : Ω × Space n → Space n := fun p => p.2 - F p.1
  let J := (P.prod (densityMeasure f)).map T
  have hYm : Measurable Y := (hF.comp measurable_fst).add measurable_snd
  have hT : Measurable T := measurable_fst.prodMk hYm
  have hR : Measurable R := measurable_snd.sub (hF.comp measurable_fst)
  have hJR : J.map R = densityMeasure f := by
    dsimp only [J]
    rw [Measure.map_map hR hT, show R ∘ T = Prod.snd by
      funext p; simp [R, T, Y, add_sub_cancel_left], measurePreserving_snd.map_eq]
  have hJY : J.map Prod.snd = densityMeasure g := by
    dsimp only [J]
    rw [Measure.map_map measurable_snd hT]
    exact hY
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (densityMeasure g) := hJY ▸
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hJ := shifted_joint_density P hF hf
  have hQ : P.prod (densityMeasure g) = (P.prod volume).withDensity
      (fun p => ENNReal.ofReal (g p.2)) := prod_withDensity_right hg.ennreal_ofReal
  have hi := Integrable.comp_measurable (hJR ▸ hfi :
    Integrable (fun z => Real.log (f z)) (J.map R)) hR
  have hj := Integrable.comp_measurable (hJY ▸ hgi :
    Integrable (fun z => Real.log (g z)) (J.map Prod.snd)) measurable_snd
  have hk := kl_of_densities (P.prod volume) (P := J)
    (f := fun p => f (R p)) (g := fun p => g p.2) (hf.comp hR)
    (hg.comp measurable_snd) (fun p => hfp (R p)) (fun p => hgp p.2) hJ hQ hi hj
  change klDiv J ((Measure.map Prod.fst (P.prod (densityMeasure f))).prod
    (Measure.map Y (P.prod (densityMeasure f)))) ≠ ∞ ∧
      (klDiv J ((Measure.map Prod.fst (P.prod (densityMeasure f))).prod
        (Measure.map Y (P.prod (densityMeasure f))))).toReal =
          differentialEntropy (densityMeasure g) - differentialEntropy (densityMeasure f)
  rw [measurePreserving_fst.map_eq, hY]
  refine ⟨hk.1, ?_⟩
  rw [hk.2, ← integral_map hR.aemeasurable hf.log.aestronglyMeasurable,
    ← integral_map measurable_snd.aemeasurable hg.log.aestronglyMeasurable,
    hJR, hJY, entropy_density hg hgp, entropy_density hf hfp, integral_neg, integral_neg]
  ring

end Networks.NoisyGaussian
