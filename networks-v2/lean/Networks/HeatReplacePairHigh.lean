import Networks.HeatReplacePair
import Networks.HeatReplaceHigh
import Networks.HeatReplaceLinearMoment
import Networks.HeatCovarianceMeasure
import Networks.RangeHeatExperiment
import Networks.HeatReplaceMean

/-! The centered high spectral term on the two Gaussian transports. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Matrix Letters.Channel
open Heat HeatFlow Lupin LupinDiscrete CoreScore
open scoped ENNReal InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable {X : Experiment V n Δ ε l T} {i : V} {C : ℝ}

local notation "E" => Space n
local notation "Label" => Alphabet X.S (i, false)
local notation "obs" => (fun ω : X.Atom => ω (i, false))
local notation "weight" => Posterior.marginal obs X.q
local notation "F" => X.Fstar i

private theorem integral_highLabelLaw (f : Label → ℝ) :
    (∫ b, f b ∂X.highLabelLaw i) = ∑ b, weight b * f b := by
  let : IsProbabilityMeasure (law X.q) := law_probability X.hq
  have he : mass (X.highLabelLaw i) = weight := by
    exact (mass_map (law X.q) (measurable_of_finite obs)).trans
      (congrArg (Posterior.marginal obs) (mass_law X.hq.1))
  rw [← law_mass (X.highLabelLaw i), integral_finiteLaw _ (mass_mem_simplex (X.highLabelLaw i)), he]

private theorem label_action_memLp {U J : Type} [MeasurableSpace U] [MeasurableSpace J]
    [Fintype J] [MeasurableSingletonClass J] {μ : Measure U}
    (Q : J → CovMatrix n) {A : U → J} {Z : U → E}
    (hA : Measurable A) (hZ : Measurable Z) (hZ₂ : MemLp Z 2 μ) :
    MemLp (fun z => (Q (A z)).toEuclideanLin (Z z)) 2 μ := by
  let B (j : J) := (Q j).toEuclideanLin.toContinuousLinearMap
  apply hZ₂.of_le_mul (c := ∑ j, ‖B j‖) (measurable_projected Q hA hZ).aestronglyMeasurable
  exact ae_of_all _ fun z => ((B (A z)).le_opNorm (Z z)).trans <|
    mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => norm_nonneg (B j)) (Finset.mem_univ _))
      (norm_nonneg _)

namespace Pair

variable (P : Pair X i C)

local notation "Aobs" => (fun z : PairSpace X => Prod.fst (Prod.fst z) (i, false))
local notation "δ" => (fun z : PairSpace X => weakDraw X i (Prod.fst z) - Prod.snd z)
local notation "G" => (Prod.snd : PairSpace X → E)
local notation "a" => (physicalT l / ε)

private theorem measurable_delta : Measurable δ :=
  ((measurable_weakDraw X i).comp measurable_fst).sub measurable_snd

private theorem memLp_delta : MemLp δ 2 P.η :=
  (memLp_two_iff_integrable_sq_norm (measurable_delta (X := X) (i := i)).aestronglyMeasurable).2
    P.modifiedCost.1

private theorem memLp_reference : MemLp G 2 P.η := by
  have h := IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : E) (smallCov X i))
  rw [← P.reference_marginal] at h
  exact h.comp_of_map measurable_snd.aemeasurable

private theorem label_noise_eq :
    P.η.map (fun z : PairSpace X => (z.1.1 (i, false), z.1.2.1)) =
      (X.highLabelLaw i).prod (multivariateGaussian 0 (a • (1 : CovMatrix n))) := by
  let f : X.Atom × E → Label × E := Prod.map obs id
  have hf : Measurable f := (measurable_of_finite obs).prodMap measurable_id
  have h := congrArg (Measure.map f) P.atom_noise
  rw [Measure.map_map hf (by fun_prop)] at h
  rw [← Measure.map_prod_map _ _ (measurable_of_finite obs) measurable_id, Measure.map_id] at h
  exact h

private theorem fresh_marginal :
    P.η.map (fun z : PairSpace X => z.1.2.1) = multivariateGaussian 0 (a • (1 : CovMatrix n)) :=
  map_right_of_joint_prod (measurable_of_finite obs |>.comp (measurable_fst.comp measurable_fst))
    (measurable_fst.comp (measurable_snd.comp measurable_fst)) P.label_noise_eq

private theorem reference_coefficient_moments (Q : Label → CovMatrix n) :
    (∫ z, ‖(Q (Aobs z)).toEuclideanLin (G z)‖ ^ 2 ∂P.η) =
      ∑ b, weight b * ∫ z, ‖(Q b).toEuclideanLin (G z)‖ ^ 2 ∂P.η := by
  let ν := X.highLabelLaw i
  let ρ := multivariateGaussian (0 : E) (smallCov X i)
  have hm := measurable_projected Q (Ω := Label × E) measurable_fst measurable_snd
  have h₂ : MemLp (fun z : Label × E => (Q z.1).toEuclideanLin z.2) 2 (ν.prod ρ) :=
    label_action_memLp Q measurable_fst measurable_snd
      ((IsGaussian.memLp_two_id (μ := ρ)).comp_snd ν)
  have hi := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).1 h₂
  have hA : Measurable Aobs :=
    (measurable_of_finite obs).comp (measurable_fst.comp measurable_fst)
  have hmap := integral_map (μ := P.η) (hA.prodMk measurable_snd).aemeasurable
    (hm.norm.pow_const 2).aestronglyMeasurable
  rw [P.reference] at hmap
  rw [← hmap]
  change (∫ z : Label × E, ‖(Q z.1).toEuclideanLin z.2‖ ^ 2 ∂ν.prod ρ) = _
  rw [integral_prod _ hi]
  change (∫ b, ∫ z, ‖(Q b).toEuclideanLin z‖ ^ 2 ∂ρ ∂X.highLabelLaw i) = _
  rw [integral_highLabelLaw]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hb : Measurable (fun x : E => ‖(Q b).toEuclideanLin x‖ ^ 2) :=
    (Q b).toEuclideanLin.continuous_of_finiteDimensional.measurable.norm.pow_const 2
  rw [← integral_map measurable_snd.aemeasurable hb.aestronglyMeasurable, P.reference_marginal]

private theorem independent_reference_coefficient_bound (Q : Label → CovMatrix n) :
    (∑ b, weight b * ∫ z, ‖(Q b).toEuclideanLin (G z)‖ ^ 2 ∂P.η) ≤
      (2 * a) * ∑ b, weight b * froSq (Q b) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_left_comm (2 * a)]
  refine mul_le_mul_of_nonneg_left ?_ (HeatPosterior.marginal_nonneg X.hq.1 obs b)
  have hb : Measurable (fun x : E => ‖(Q b).toEuclideanLin x‖ ^ 2) :=
    (Q b).toEuclideanLin.continuous_of_finiteDimensional.measurable.norm.pow_const 2
  rw [← integral_map measurable_snd.aemeasurable hb.aestronglyMeasurable, P.reference_marginal]
  exact gaussian_linear_secondMoment_le (Q b) (X.highReplacementCov_posSemidef i)
    (X.highReplacementCov_upper i)

private theorem independent_displacement_moment (Q : Label → CovMatrix n) :
    (∑ b, weight b * ∫ z, ‖(Q b).toEuclideanLin (δ z)‖ ^ 2 ∂P.η) =
      secondMoment (P.η.prod (X.highLabelLaw i))
        (fun z => (Q z.2).toEuclideanLin (δ z.1)) := by
  let ν := X.highLabelLaw i
  have hm := (measurable_delta (X := X) (i := i)).comp
    (measurable_fst : Measurable (Prod.fst : PairSpace X × Label → PairSpace X))
  have h₂ := label_action_memLp Q measurable_snd hm (P.memLp_delta.comp_fst ν)
  have hi := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).1 h₂
  symm
  change (∫ z : PairSpace X × Label, ‖(Q z.2).toEuclideanLin ((δ ∘ Prod.fst) z)‖ ^ 2
    ∂P.η.prod ν) = _
  rw [integral_prod_symm _ hi]
  exact integral_highLabelLaw (fun b => ∫ z, ‖(Q b).toEuclideanLin (δ z)‖ ^ 2 ∂P.η)

private theorem displacement_eq_zero (hF : F = 0) : δ =ᵐ[P.η] 0 := by
  have hi : (∫ z, ‖δ z‖ ^ 2 ∂P.η) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    simpa only [hF, mul_zero] using P.modifiedCost.2
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) P.modifiedCost.1).mp hi
  filter_upwards [hz] with z hz
  change δ z = 0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

set_option maxHeartbeats 1500000 in
/-- Center the large spectral modes and bound their pairing with the
reference Gaussian on the final conditional coupling. -/
theorem high_linear_le (hC : 0 ≤ C) (hFaint : X.Faint C)
    {j : ℝ} (hj : 0 ≤ j) {M : Label → CovMatrix n} (hM : ∀ b, (M b).IsHermitian)
    (henergy : ∑ b, weight b * froSq (M b) ≤ 2 * j) :
    let h := 1 + Real.sqrt (j / F)
    (∫ z, ⟪δ z, (highPart h (hM (Aobs z)) -
      ∑ b, weight b • highPart h (hM b)).toEuclideanLin (G z)⟫_ℝ ∂P.η) ≤
      (4 * Real.sqrt (72 * C + 60)) * (Real.sqrt (ε ^ 2 * F) * Real.sqrt (a * j)) := by
  intro h
  have hF0 := X.Fstar_nonneg i
  rcases hF0.eq_or_lt with hzero | hF
  · have hs : (fun z => ⟪δ z, (highPart h (hM (Aobs z)) -
        ∑ b, weight b • highPart h (hM b)).toEuclideanLin (G z)⟫_ℝ) =ᵐ[P.η]
          fun _ => (0 : ℝ) := by
      filter_upwards [P.displacement_eq_zero hzero.symm] with z hz
      change δ z = 0 at hz
      simp only [hz, inner_zero_left]
    rw [integral_congr_ae hs]
    simp [hzero.symm]
  let Q (b : Label) := highProjection h (hM b)
  let H (b : Label) := highPart h (hM b)
  let B := (72 * C + 60) * (ε ^ 2 * F)
  have hQ (b : Label) : (Q b).IsHermitian := (highProjection_posSemidef h (hM b)).isHermitian
  have hQQ (b : Label) : Q b * Q b = Q b := highProjection_sq h (hM b)
  have hq := HeatPosterior.marginal_nonneg X.hq.1 obs
  have hRank : (∫ b, (Q b).trace ∂X.highLabelLaw i) ≤ 2 * F := by
    have hm : (∫ b, froSq (M b) ∂X.highLabelLaw i) ≤ 2 * j := by
      rw [integral_highLabelLaw]
      exact henergy
    exact highProjection_expected_rank_le (X.highLabelLaw i) hM hF hj hm
  have hZ : Measurable (fun z : PairSpace X => z.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hf : Measurable (fun z : PairSpace X => z.1.1) := measurable_fst.comp measurable_fst
  have hA := (measurable_of_finite obs).comp hf
  have hδ₂ := P.memLp_delta
  have hG₂ := P.memLp_reference
  have hP₂ := memLp_projected Q hQ hQQ hA (measurable_delta (X := X) (i := i)) hδ₂
  have hH₂ := label_action_memLp H hA measurable_snd hG₂
  have hd : (∫ z, ‖(Q (Aobs z)).toEuclideanLin (δ z)‖ ^ 2 ∂P.η) ≤ B :=
    X.high_projected_displacement_le i hC hFaint P.η hf P.atom_law Q hQ hQQ
      hZ measurable_snd P.label_noise_eq P.reference hRank
  have hdi : (∑ b, weight b * ∫ z, ‖(Q b).toEuclideanLin (δ z)‖ ^ 2 ∂P.η) ≤ B := by
    have dd := X.high_projected_displacement_indep_le i hC hFaint P.η hf P.atom_law Q hQ hQQ
      hZ measurable_snd P.fresh_marginal P.reference_marginal hRank
    change secondMoment (P.η.prod (X.highLabelLaw i))
      (fun z => (Q z.2).toEuclideanLin (δ z.1)) ≤ B at dd
    exact (P.independent_displacement_moment Q).trans_le dd
  have ha0 : 0 ≤ a := div_nonneg X.reg.links.t_pos.le X.reg.eps_pos.le
  have hHi : (∑ b, weight b * ∫ z, ‖(H b).toEuclideanLin (G z)‖ ^ 2 ∂P.η) ≤
      4 * (a * j) := by
    refine (P.independent_reference_coefficient_bound H).trans ?_
    have hhigh : (∑ b, weight b * froSq (H b)) ≤ 2 * j :=
      (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (froSq_highPart_le h (hM b)) (hq b)).trans
        henergy
    linarith only [mul_le_mul_of_nonneg_left hhigh (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha0)]
  have hHact : (∫ z, ‖(H (Aobs z)).toEuclideanLin (G z)‖ ^ 2 ∂P.η) ≤ 4 * (a * j) :=
    (P.reference_coefficient_moments H).trans_le hHi
  have hp := abs_integral_centered_high_le weight hq Aobs hM h hδ₂ hG₂ hP₂ hH₂
  refine (le_abs_self _).trans (hp.trans ?_)
  unfold secondMomentRoot
  calc
    _ ≤ Real.sqrt B * Real.sqrt (4 * (a * j)) + Real.sqrt B * Real.sqrt (4 * (a * j)) :=
      add_le_add
        (mul_le_mul (Real.sqrt_le_sqrt hd) (Real.sqrt_le_sqrt hHact) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))
        (mul_le_mul (Real.sqrt_le_sqrt hdi) (Real.sqrt_le_sqrt hHi) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))
    _ = _ := by
      have hs4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show B = (72 * C + 60) * (ε ^ 2 * F) from rfl,
        Real.sqrt_mul (by positivity : 0 ≤ 72 * C + 60),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs4]
      ring

/-- The high part of the actual centered score derivative in the replacement
estimate. -/
theorem high_centered_linear_le (hC : 0 ≤ C) (hFaint : X.Faint C)
    (α β u : ℝ) (hu : 0 ≤ u) :
    let N := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
    let j := (X.vertex i α β).j u
    let M := fun b : Label =>
      meanScoreDerivative X.q (X.A i) N (X.emit (i, false) b) - fisher X.q (X.A i) N
    let h := 1 + Real.sqrt (j / F)
    let hM : ∀ b, (M b).IsHermitian := fun b =>
      (meanScoreDerivative_symm (X.A i)
        ((PosDef.one.smul (add_pos_of_pos_of_nonneg (physicalR_pos l) hu)).add_posSemidef
          ((spectralCap_posSemidef (by norm_num) (X.hH i)).smul X.reg.links.t_pos.le))
        (X.emit (i, false) b)).sub (replacement_fisher_bounds X i hu).1.isHermitian
    (∫ z, ⟪δ z, (highPart h (hM (Aobs z)) -
      ∑ b, weight b • highPart h (hM b)).toEuclideanLin (G z)⟫_ℝ ∂P.η) ≤
      (4 * Real.sqrt (72 * C + 60)) * (Real.sqrt (ε ^ 2 * F) * Real.sqrt (a * j)) := by
  intro N j M h hM
  have hb : ∑ b, weight b * froSq (M b) ≤ 2 * j := experiment_centered_bessel X i α β u hu
  have hj : 0 ≤ j := by
    have hn : 0 ≤ ∑ b, weight b * froSq (M b) := Finset.sum_nonneg fun b _ =>
      mul_nonneg (HeatPosterior.marginal_nonneg X.hq.1 obs b) (froSq_nonneg _)
    linarith only [hn, hb]
  exact P.high_linear_le hC hFaint hj hM hb

end Pair
end Networks.HeatReplace
