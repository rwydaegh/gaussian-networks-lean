import Networks.HeatReplacePadding
import Networks.HeatShiftNoiseLaws
import Networks.HeatFlowData
import Networks.HeatSplitTriple
import Networks.HeatExperiment

/-! Marginals of the physical replacement coupling. The two fresh
Gaussian terms are shared between the two observations. They leave the
displacement unchanged even if the first padding matrix is singular. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Matrix Letters.Channel Heat HeatFlow LupinDiscrete
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal MatrixOrder

variable {U : Type*} [MeasurableSpace U] {n : ℕ}

local notation "E" => Space n

/-- Adding an arbitrary independent Gaussian by a product construction. -/
theorem map_shared_add (η : Measure U) [IsProbabilityMeasure η]
    {x : U → E} (hx : Measurable x) (R : CovMatrix n) :
    (η.prod (multivariateGaussian 0 R)).map (fun z => x z.1 + z.2) =
      gaussianSmooth R (η.map x) := by
  let : IsProbabilityMeasure (η.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  rw [gaussianSmooth, addNoise_eq_map_prod]
  have he := Measure.map_prod_map η (multivariateGaussian 0 R) hx
    (measurable_id : Measurable (id : E → E))
  rw [Measure.map_id] at he
  rw [he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Apply a common Gaussian shift to both observations, in two stages. -/
def paddedCoupling (η : Measure U) (x g : U → E) (K W : CovMatrix n) : Measure (E × E) :=
  ((η.prod (multivariateGaussian 0 K)).prod (multivariateGaussian 0 W)).map
    (fun z => (x z.1.1 + z.1.2 + z.2, g z.1.1 + z.1.2 + z.2))

theorem paddedCoupling_fst (η : Measure U) [IsProbabilityMeasure η]
    {x g : U → E} (hx : Measurable x) (hg : Measurable g)
    {K W : CovMatrix n} (hK : K.PosSemidef) (hW : W.PosSemidef) :
    (paddedCoupling η x g K W).map Prod.fst = gaussianSmooth (K + W) (η.map x) := by
  let : IsProbabilityMeasure (η.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  rw [paddedCoupling, Measure.map_map measurable_fst (by fun_prop)]
  change ((η.prod (multivariateGaussian 0 K)).prod (multivariateGaussian 0 W)).map
    (fun z => x z.1.1 + z.1.2 + z.2) = _
  rw [map_shared_add _ (x := fun z : U × E => x z.1 + z.2) (by fun_prop), map_shared_add η hx,
    gaussianSmooth_gaussianSmooth hK hW]

theorem paddedCoupling_snd (η : Measure U) [IsProbabilityMeasure η]
    {x g : U → E} (hx : Measurable x) (hg : Measurable g)
    {K W : CovMatrix n} (hK : K.PosSemidef) (hW : W.PosSemidef) :
    (paddedCoupling η x g K W).map Prod.snd = gaussianSmooth (K + W) (η.map g) := by
  let : IsProbabilityMeasure (η.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  rw [paddedCoupling, Measure.map_map measurable_snd (by fun_prop)]
  change ((η.prod (multivariateGaussian 0 K)).prod (multivariateGaussian 0 W)).map
    (fun z => g z.1.1 + z.1.2 + z.2) = _
  rw [map_shared_add _ (x := fun z : U × E => g z.1 + z.2) (by fun_prop), map_shared_add η hg,
    gaussianSmooth_gaussianSmooth hK hW]

theorem paddedCoupling_cost (η : Measure U) [IsProbabilityMeasure η]
    {x g : U → E} (hx : Measurable x) (hg : Measurable g)
    (K W : CovMatrix n) :
    (∫ z, ‖z.1 - z.2‖ ^ 2 ∂paddedCoupling η x g K W) =
      ∫ w, ‖x w - g w‖ ^ 2 ∂η := by
  rw [paddedCoupling, integral_map (by fun_prop) (by fun_prop)]
  simp only [add_sub_add_right_eq_sub]
  rw [integral_fun_fst (fun z : U × E => ‖x z.1 - g z.1‖ ^ 2),
    integral_fun_fst (fun w : U => ‖x w - g w‖ ^ 2)]
  simp

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {p : Ω → ℝ}

/-- The mixture has Gaussian components with their common physical covariance. -/
theorem gaussianSmooth_finite (hp : p ∈ Posterior.simplex Ω)
    (X : Ω → E) {N : CovMatrix n} (hN : N.PosDef) :
    gaussianSmooth N ((law p).map X) = densityMeasure (mixtureDensity p X N) := by
  let : IsProbabilityMeasure (law p) := law_probability hp
  have hm : Measurable X := measurable_of_finite _
  rw [← map_shared_add _ hm, Split.finite_prod_image p _ (by fun_prop),
    densityMeasure, mixtureDensity_measure X hN hp.1]
  exact Finset.sum_congr rfl fun ω _ => congrArg (fun μ : Measure E => ENNReal.ofReal (p ω) • μ)
    (map_add_multivariateGaussian_zero N (X ω))

theorem gaussianSmooth_mixture (hp : p ∈ Posterior.simplex Ω)
    (X : Ω → E) {N R : CovMatrix n} (hN : N.PosDef) (hR : R.PosSemidef) :
    gaussianSmooth R (densityMeasure (mixtureDensity p X N)) =
      densityMeasure (mixtureDensity p X (N + R)) := by
  let : IsProbabilityMeasure (law p) := law_probability hp
  have hm : Measurable X := measurable_of_finite _
  let : IsProbabilityMeasure ((law p).map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [← gaussianSmooth_finite hp X hN, gaussianSmooth_gaussianSmooth hN.posSemidef hR,
    gaussianSmooth_finite hp X (hN.add_posSemidef hR)]

/-- The projections of the final joint law are the actual and Gaussian-
replaced finite mixtures, with the original covariance split restored. -/
theorem paddedCoupling_marginals (η : Measure U) [IsProbabilityMeasure η]
    {x g : U → E} (hx : Measurable x) (hg : Measurable g)
    (hp : p ∈ Posterior.simplex Ω) (X A : Ω → E)
    {N R K W : CovMatrix n} (hN : N.PosDef) (hR : R.PosDef)
    (hK : K.PosSemidef) (hW : W.PosSemidef)
    (hact : η.map x = densityMeasure (mixtureDensity p X N))
    (href : η.map g = densityMeasure (mixtureDensity p A R)) :
    let μ := paddedCoupling η x g K W
    μ.map Prod.fst = densityMeasure (mixtureDensity p X (N + (K + W))) ∧
    μ.map Prod.snd = densityMeasure (mixtureDensity p A (R + (K + W))) := by
  dsimp only
  rw [paddedCoupling_fst η hx hg hK hW, paddedCoupling_snd η hx hg hK hW, hact, href,
    gaussianSmooth_mixture hp X hN (hK.add hW), gaussianSmooth_mixture hp A hR (hK.add hW)]
  exact ⟨rfl,rfl⟩

/-- A signal may depend on the input through a single observed coordinate.
The Gaussian need only be independent of that observation. -/
theorem mixture_of_label_noise {I : Type*} [MeasurableSpace I]
    (η : Measure U) (hp : p ∈ Posterior.simplex Ω)
    {obs : Ω → I} (ho : Measurable obs)
    {A : I → E} (hA : Measurable A)
    {j : U → I} {g : U → E} (hj : Measurable j) (hg : Measurable g)
    {R : CovMatrix n} (hR : R.PosDef)
    (hjoint : η.map (fun w => (j w, g w)) =
      ((law p).map obs).prod (multivariateGaussian 0 R)) :
    η.map (fun w => A (j w) + g w) = densityMeasure (mixtureDensity p (A ∘ obs) R) := by
  let : IsProbabilityMeasure (law p) := law_probability hp
  let : IsProbabilityMeasure ((law p).map obs) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  have he := map_shared_add ((law p).map obs) hA R
  rw [Measure.map_map hA ho, gaussianSmooth_finite hp _ hR, ← hjoint,
    Measure.map_map (by fun_prop) (by fun_prop)] at he
  exact he

open CoreScore Lupin

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T)

theorem split_variance_bounds (reg : Regime Δ ε l T) :
    0 < physicalT l / ε ∧ 4 * (physicalT l / ε) ≤ 1 ∧ physicalT l ≤ physicalT l / ε := by
  have he := reg.eps_pos
  have ht := reg.links.t_pos
  have hu : physicalT l / ε ≤ ε := by
    rw [div_le_iff₀ he, ← sq]
    exact reg.t.trans (by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) reg.eps_sq 2)
  exact ⟨div_pos ht he, by linarith only [hu,reg.eps_milli],
    (le_div_iff₀ he).mpr (mul_le_of_le_one_right ht.le reg.eps_one)⟩

theorem padding_bounds (i : V) {u : ℝ} (hu : 0 ≤ u) :
    let a := physicalT l / ε
    let R := a • (1 : CovMatrix n) + physicalT l • X.Z i
    let M := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
    R.PosDef ∧ R ≤ (2 * a) • (1 : CovMatrix n) ∧
      (1 / 2 : ℝ) • (1 : CovMatrix n) ≤ M ∧
      ((4 * a) • M - R).PosSemidef ∧ ((1 - 4 * a) • M).PosSemidef := by
  intro a R M
  obtain ⟨ha, ha4, hat⟩ := split_variance_bounds X.reg
  have hZ : (X.Z i).PosSemidef := Heat.spectralCap_posSemidef (by norm_num) (X.hH i)
  have ht := X.reg.links.t_pos.le
  have hR : R.PosDef := (PosDef.one.smul ha).add_posSemidef (hZ.smul ht)
  have hI : (0 : CovMatrix n) ≤ 1 := PosSemidef.one.nonneg
  have hM : (1 / 2 : ℝ) • (1 : CovMatrix n) ≤ M :=
    (smul_le_smul_of_nonneg_right (by linarith only [hu, X.reg.r_lo] :
      1 / 2 ≤ physicalR l + u) hI).trans (le_add_of_nonneg_right (hZ.smul ht).nonneg)
  have hM0 : M.PosSemidef := nonneg_iff_posSemidef.mp
    ((PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).nonneg.trans hM)
  have hR' : R ≤ (2 * a) • (1 : CovMatrix n) := by
    have huZ : X.Z i ≤ (3 / 20 : ℝ) • (1 : CovMatrix n) :=
      Matrix.le_iff.mpr (Heat.spectralCap_le_identity _ (X.hH i))
    have hu' : physicalT l • X.Z i ≤ a • (1 : CovMatrix n) := by
      refine (smul_le_smul_of_nonneg_left huZ ht).trans ?_
      rw [smul_smul]
      exact smul_le_smul_of_nonneg_right
        ((mul_le_of_le_one_right ht (by norm_num : (3 / 20 : ℝ) ≤ 1)).trans hat) hI
    rw [two_mul, add_smul]
    exact add_le_add le_rfl hu'
  exact ⟨hR,hR',hM,padding_posSemidef ha.le hR' hM,hM0.smul (sub_nonneg.mpr ha4)⟩

set_option maxHeartbeats 600000 in
/-- Once the two transports have been performed, only the joint laws
of the atom with the initial fresh noise, and the A label with the
independently transported Gaussian, enter the entropy comparison. -/
theorem paddedCoupling_physical (i : V) {u : ℝ} (hu : 0 ≤ u)
    (η : Measure U) [IsProbabilityMeasure η]
    {atom : U → X.Atom} {z gp : U → E}
    (ha : Measurable atom) (hz : Measurable z) (hg : Measurable gp)
    (hact : η.map (fun w => (atom w, z w)) =
      (law X.q).prod (multivariateGaussian 0 ((physicalT l / ε) • (1 : CovMatrix n))))
    (href : η.map (fun w => (atom w (i,false), gp w)) =
      ((law X.q).map (fun ω => ω (i,false))).prod (multivariateGaussian 0
        ((physicalT l / ε) • (1 : CovMatrix n) + physicalT l • X.Z i))) :
    let a := physicalT l / ε
    let R := a • (1 : CovMatrix n) + physicalT l • X.Z i
    let M := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
    let x := fun w => X.A i (atom w) + (Real.sqrt (physicalT l) • X.L i (atom w) + z w)
    let g := fun w => X.A i (atom w) + gp w
    let μ := paddedCoupling η x g ((4 * a) • M - R) ((1 - 4 * a) • M)
    μ.map Prod.fst = densityMeasure (mixtureDensity X.q
      (fun ω => X.A i ω + Real.sqrt (physicalT l) • X.L i ω) ((physicalR l + u) • 1)) ∧
    μ.map Prod.snd = densityMeasure (mixtureDensity X.q (X.A i) M) ∧
    (∫ y, ‖y.1 - y.2‖ ^ 2 ∂μ) =
      ∫ w, ‖(Real.sqrt (physicalT l) • X.L i (atom w) + z w) - gp w‖ ^ 2 ∂η := by
  intro a R M x g μ
  let Y := fun ω => X.A i ω + Real.sqrt (physicalT l) • X.L i ω
  let obs : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
  have ho : Measurable obs := measurable_of_finite _
  have hA : Measurable (X.A i) := measurable_of_finite _
  have hL : Measurable (X.L i) := measurable_of_finite _
  have hx : Measurable x := by unfold x; fun_prop
  have hgm : Measurable g := by unfold g; fun_prop
  obtain ⟨hR,_,_,hK,hW⟩ := padding_bounds X i hu
  have hN : (a • (1 : CovMatrix n)).PosDef := PosDef.one.smul (split_variance_bounds X.reg).1
  have h₁ : η.map x = densityMeasure (mixtureDensity X.q Y (a • 1)) := by
    have hu := mixture_of_label_noise η X.hq measurable_id (measurable_of_finite Y)
      ha hz hN (by rw [Measure.map_id]; exact hact)
    refine Eq.trans ?_ hu
    exact congrArg (fun f => η.map f) (funext fun w => (add_assoc _ _ _).symm)
  have h₂ : η.map g = densityMeasure (mixtureDensity X.q (X.A i) R) :=
    mixture_of_label_noise η X.hq ho (measurable_of_finite (X.emit (i,false)))
      (ho.comp ha) hg hR href
  have h := paddedCoupling_marginals η hx hgm X.hq Y (X.A i) hN hR hK hW h₁ h₂
  dsimp only at h
  have hsum : a • (1 : CovMatrix n) + (M - R) = (physicalR l + u) • 1 := by
    dsimp only [M, R, replacementNoise]
    abel
  rw [padding_add_remaining, hsum, add_sub_cancel] at h
  refine ⟨h.1,h.2,?_⟩
  rw [show μ = _ from rfl, paddedCoupling_cost η hx hgm]
  simp only [x,g,add_sub_add_left_eq_sub]

end Networks.HeatReplace
