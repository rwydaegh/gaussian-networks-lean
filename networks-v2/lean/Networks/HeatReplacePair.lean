import Networks.HeatReplaceJoint
import Networks.HeatReplaceTransport
import Networks.HeatReplaceHighKL

/-! Extend the first replacement experiment by a Gaussian independent
of A's label. Keep the two original noise coordinates in the same space. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory InformationTheory Matrix Letters.Channel
open Heat HeatFlow LupinDiscrete Heat.Resample CoreScore Lupin
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {U I : Type} [MeasurableSpace U] [MeasurableSpace I] {n : ℕ}

local notation "E" => Space n

/-- This second coupling only pays for the information between the
Gaussian and the selected label. The first coordinate is left unchanged. -/
theorem conditional_transport_real (μ : Measure U) [IsProbabilityMeasure μ]
    {j : U → I} {x : U → E} (hj : Measurable j) (hx : Measurable x)
    [MeasurableSpace.CountableOrCountablyGenerated I E]
    {R : CovMatrix n} (hR : R.PosDef) {a D : ℝ} (ha : 0 ≤ a)
    (hR' : R ≤ (2 * a) • (1 : CovMatrix n))
    (hD : 0 ≤ D) (hm : μ.map x = multivariateGaussian 0 R)
    (hi : klDiv (μ.map (fun w => (j w, x w))) ((μ.map j).prod (μ.map x)) ≤ ENNReal.ofReal D) :
    ∃ η : Measure (U × E), IsProbabilityMeasure η ∧ η.map Prod.fst = μ ∧
      η.map (fun y => (j y.1, y.2)) = (μ.map j).prod (multivariateGaussian 0 R) ∧
      Integrable (fun y => ‖x y.1 - y.2‖ ^ 2) η ∧
      (∫ y, ‖x y.1 - y.2‖ ^ 2 ∂η) ≤ 4 * (a * D) := by
  rw [hm] at hi
  obtain ⟨post, _, hη, hfst, hprod, hcost⟩ := gaussian_transport_extend μ hj hx hR
  let η := μ ⊗ₘ post.comap (fun w => (j w, x w)) (hj.prodMk hx)
  let d : U × E → ℝ := fun y => ‖x y.1 - y.2‖ ^ 2
  have hd : Measurable d := ((hx.comp measurable_fst).sub measurable_snd).norm.pow_const 2
  have hn : 0 ≤ᵐ[η] d := ae_of_all _ fun _ => sq_nonneg _
  have hnorm := cross_opNorm_le_of_psd_le_smul_one (by positivity) hR.posSemidef hR'
  have hu : (∫⁻ y, ENNReal.ofReal (d y) ∂η) ≤ ENNReal.ofReal (4 * (a * D)) := by
    refine hcost.trans ((mul_le_mul_right hi _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖R‖)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right hnorm hD])
  have hint : Integrable d η :=
    ⟨hd.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hu
  exact ⟨η,hη,hfst,hprod,hint,hu⟩

private theorem cost_add {μ : Measure U} {x y : U → E} (hx : Measurable x) (hy : Measurable y)
    (hi : Integrable (fun z => ‖x z‖ ^ 2) μ) (hj : Integrable (fun z => ‖y z‖ ^ 2) μ) :
    Integrable (fun z => ‖x z + y z‖ ^ 2) μ ∧
      (∫ z, ‖x z + y z‖ ^ 2 ∂μ) ≤
        2 * ((∫ z, ‖x z‖ ^ 2 ∂μ) + (∫ z, ‖y z‖ ^ 2 ∂μ)) := by
  have hl (z : U) : ‖x z + y z‖ ^ 2 ≤ 2 * (‖x z‖ ^ 2 + ‖y z‖ ^ 2) := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith only [sq_nonneg (‖x z‖ - ‖y z‖)])
  have hu := (hi.add hj).const_mul 2
  have hk : Integrable (fun z => ‖x z + y z‖ ^ 2) μ := hu.mono'
    (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hl z)
  refine ⟨hk, (integral_mono hk hu hl).trans_eq ?_⟩
  simp only [Pi.add_apply, integral_const_mul, integral_add hi hj]

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T)

abbrev FirstSpace (X : Experiment V n Δ ε l T) := X.Atom × (E × E)
abbrev PairSpace (X : Experiment V n Δ ε l T) := FirstSpace X × E

def smallCov (i : V) : CovMatrix n := (physicalT l / ε) • 1 + physicalT l • X.Z i

def weakDraw (i : V) (w : FirstSpace X) : E :=
  Real.sqrt (physicalT l) • X.L i w.1 + w.2.1

theorem measurable_weakDraw (i : V) : Measurable (weakDraw X i) := by
  have hL : Measurable (X.L i) := measurable_of_finite _
  unfold weakDraw
  fun_prop

/-- The first Gaussian coordinate is fresh. G is its transport together
with the interference. G' has the same Gaussian law independently of the
selected input label. Neither conditional transport changes any earlier
coordinate. -/
structure Pair (i : V) (C : ℝ) where
  ν : X.Rest i → Measure (E × E)
  prob : ∀ j, IsProbabilityMeasure (ν j)
  η : Measure (PairSpace X)
  probη : IsProbabilityMeasure η
  left : η.map Prod.fst = wordNoiseLaw X.q (X.rest i) ν
  fresh : ∀ j, (ν j).map Prod.fst = multivariateGaussian 0 ((physicalT l / ε) • 1)
  gaussian : (wordNoiseLaw X.q (X.rest i) ν).map (fun z => z.2.2) =
    multivariateGaussian 0 (smallCov X i)
  reference : η.map (fun z => (z.1.1 (i,false), z.2)) =
    ((law X.q).map (fun ω => ω (i,false))).prod (multivariateGaussian 0 (smallCov X i))
  dist : Integrable (fun z => ‖weakDraw X i z - z.2.2‖ ^ 2) (wordNoiseLaw X.q (X.rest i) ν)
  cost : (∫ z, ‖weakDraw X i z - z.2.2‖ ^ 2 ∂wordNoiseLaw X.q (X.rest i) ν) ≤
    (12 * C) * ε * X.Fstar i
  changeInt : Integrable (fun z => ‖z.1.2.2 - z.2‖ ^ 2) η
  changeCost : (∫ z, ‖z.1.2.2 - z.2‖ ^ 2 ∂η) ≤ 4 * (physicalT l / ε * X.D i)

attribute [instance] Pair.probη

namespace Pair

variable {X} {i : V} {C : ℝ} (P : Pair X i C)

theorem atom_noise :
    P.η.map (fun z => (z.1.1,z.1.2.1)) =
      (law X.q).prod (multivariateGaussian 0 ((physicalT l / ε) • 1)) :=
  extension_atom_noise X i P.ν P.η P.fresh P.left

theorem atom_law : P.η.map (fun z => z.1.1) = law X.q := by
  have he := wordNoiseLaw_atom X i P.ν P.fresh
  rw [← P.left, Measure.map_map measurable_fst measurable_fst] at he
  exact he

theorem draw_law : P.η.map (fun z => weakDraw X i z.1) =
    densityMeasure (mixtureDensity X.q (fun ω => Real.sqrt (physicalT l) • X.L i ω)
      ((physicalT l / ε) • 1)) := by
  have hact : P.η.map (fun z => (z.1.1,z.1.2.1)) =
      ((law X.q).map id).prod (multivariateGaussian 0 ((physicalT l / ε) • 1)) := by
    rw [Measure.map_id]
    exact P.atom_noise
  exact mixture_of_label_noise P.η X.hq measurable_id
    (measurable_of_finite (fun ω => Real.sqrt (physicalT l) • X.L i ω))
    (measurable_fst.comp measurable_fst) (measurable_fst.comp (measurable_snd.comp measurable_fst))
    (PosDef.one.smul (split_variance_bounds X.reg).1) hact

theorem reference_marginal : P.η.map Prod.snd = multivariateGaussian 0 (smallCov X i) := by
  let : IsProbabilityMeasure (law X.q) := law_probability X.hq
  have h : Measurable (fun ω : X.Atom => ω (i,false)) := measurable_of_finite _
  let : IsProbabilityMeasure ((law X.q).map (fun ω => ω (i,false))) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance
  have he := congrArg (fun μ : Measure (Alphabet X.S (i,false) × E) => μ.map Prod.snd) P.reference
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_snd_prod, measure_univ, one_smul] at he
  exact he

theorem original_marginal : P.η.map (fun z => z.1.2.2) = multivariateGaussian 0 (smallCov X i) := by
  have he := P.gaussian
  rw [← P.left, Measure.map_map (by fun_prop) measurable_fst] at he
  exact he

theorem originalCost :
    Integrable (fun z => ‖weakDraw X i z.1 - z.1.2.2‖ ^ 2) P.η ∧
    (∫ z, ‖weakDraw X i z.1 - z.1.2.2‖ ^ 2 ∂P.η) ≤ (12 * C) * ε * X.Fstar i := by
  have h := P.dist
  have hu := P.cost
  have hm : Measurable (fun z : FirstSpace X => ‖weakDraw X i z - z.2.2‖ ^ 2) := by
    have := measurable_weakDraw X i
    fun_prop
  rw [← P.left, integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable] at h
  rw [← P.left, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable] at hu
  exact ⟨h,hu⟩

theorem modifiedCost :
    Integrable (fun z => ‖weakDraw X i z.1 - z.2‖ ^ 2) P.η ∧
    (∫ z, ‖weakDraw X i z.1 - z.2‖ ^ 2 ∂P.η) ≤ (24 * C + 8) * (ε * X.Fstar i) := by
  let x : PairSpace X → E := fun z => weakDraw X i z.1 - z.1.2.2
  let y : PairSpace X → E := fun z => z.1.2.2 - z.2
  have hw := measurable_weakDraw X i
  have hx : Measurable x := by unfold x; fun_prop
  have hy : Measurable y := by unfold y; fun_prop
  obtain ⟨hi,ho⟩ := P.originalCost
  have h := cost_add hx hy hi P.changeInt
  have he (z : PairSpace X) : x z + y z = weakDraw X i z.1 - z.2 := sub_add_sub_cancel _ _ _
  simp_rw [he] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hd : physicalT l / ε * X.D i ≤ ε * X.Fstar i := by
    have ha := mul_le_of_le_one_left (X.D_nonneg i)
      (X.high_noise_share_le.trans (X.reg.eps_sq.trans X.reg.eps_one))
    exact ha.trans ((X.D_le_highPower_Fstar i).trans
      (mul_le_mul_of_nonneg_right X.reg.eps_sq (X.Fstar_nonneg i)))
  exact (mul_le_mul_of_nonneg_left (add_le_add ho P.changeCost)
    (by norm_num : (0 : ℝ) ≤ 2)).trans (by linarith only [hd])

end Pair
end Networks.HeatReplace
