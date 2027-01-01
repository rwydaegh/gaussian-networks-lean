import Networks.HeatReplaceCollected
import Networks.HeatReplaceWhiten
import Networks.RangeHeatDecompose

/-! The two Gaussian padding steps in standardized coordinates. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Matrix Letters.Channel
open Heat HeatFlow LupinDiscrete CoreScore Lupin
open scoped MatrixOrder RealInnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    {X : Experiment V n Δ ε l T} {i : V} {C : ℝ}

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)
local notation "A₀" => Alphabet X.S (i,false)
local notation "noise" => replacementNoise (physicalR l) (physicalT l) (X.Z i)
local notation "b" => Real.sqrt (4 * (physicalT l / ε))

abbrev NormalizedSpace (X : Experiment V n Δ ε l T) := PairSpace X × E

def normalizedLabel (z : NormalizedSpace X) : A₀ := z.1.1.1 (i,false)

def normalizedDisplacement (z : NormalizedSpace X) : E :=
  weakDraw X i z.1.1 - z.1.2

def normalizedNoise {u : ℝ} (hΩ : (noise u).PosDef) (z : NormalizedSpace X) : E :=
  b⁻¹ • (covarianceSqrtEquiv hΩ).symm (z.1.2 + z.2)

theorem normalized_scale_bounds (X : Experiment V n Δ ε l T) : 0 < b ∧ b < 1 := by
  have ha := (split_variance_bounds X.reg).1
  have he := X.high_noise_share_le.trans X.reg.eps_sq
  refine ⟨Real.sqrt_pos.2 (by positivity), ?_⟩
  have hs : b ^ 2 = 4 * (physicalT l / ε) := Real.sq_sqrt (by positivity)
  nlinarith only [hs, he, X.reg.eps_milli, Real.sqrt_nonneg (4 * (physicalT l / ε)),
    mul_self_nonneg (b - 1)]

namespace Pair

variable (P : Pair X i C)

def normalizedMeasure (u : ℝ) : Measure (NormalizedSpace X) :=
  P.η.prod (multivariateGaussian 0 ((4 * (physicalT l / ε)) • (noise u) - smallCov X i))

theorem normalized_joint_law {u : ℝ} (hu : 0 ≤ u) (hΩ : (noise u).PosDef) :
    (P.normalizedMeasure u).map
      (fun z => (normalizedLabel (i := i) z, normalizedNoise hΩ z)) =
        ((P.normalizedMeasure u).map (normalizedLabel (i := i))).prod γ := by
  let a := physicalT l / ε
  let K := (4 * a) • (noise u) - smallCov X i
  let label : PairSpace X → A₀ := fun z => z.1.1 (i,false)
  let f : NormalizedSpace X → A₀ × E := fun z => (label z.1, z.1.2 + z.2)
  have hl : Measurable label := by unfold label; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hlabel : P.η.map label = (law X.q).map (fun ω => ω (i,false)) := by
    change P.η.map ((fun ω : X.Atom => ω (i,false)) ∘ (fun z => z.1.1)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), P.atom_law]
  obtain ⟨hR, hR', hM, _, _⟩ := padding_bounds X i hu
  have ha := (split_variance_bounds X.reg).1
  have hs : b ^ 2 = 4 * a := Real.sq_sqrt (by positivity)
  have href : P.η.map (fun z => (label z, z.2)) =
      (P.η.map label).prod (multivariateGaussian 0 (smallCov X i)) := by
    rw [hlabel]
    exact P.reference
  have hpad : (P.normalizedMeasure u).map f =
      (P.η.map label).prod (multivariateGaussian 0 (b ^ 2 • noise u)) := by
    rw [normalizedMeasure, show (4 * (physicalT l / ε)) • noise u - smallCov X i = K from rfl,
      map_prod_padded_gaussian P.η hl measurable_snd href, hs]
    exact congrArg (Measure.prod (P.η.map label))
      (pad_gaussian (R := smallCov X i) (H := noise u) ha.le hR.posSemidef hR' hM)
  have hlabel' : (P.normalizedMeasure u).map (normalizedLabel (i := i)) = P.η.map label := by
    change (P.η.prod (multivariateGaussian (0 : E) K)).map (label ∘ Prod.fst) = _
    rw [← Measure.map_map hl measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  let g : E → E := fun y => b⁻¹ • (covarianceSqrtEquiv hΩ).symm y
  have hg : MeasurePreserving g (multivariateGaussian 0 (b ^ 2 • noise u)) γ :=
    measurePreserving_standardize_covariance hΩ (normalized_scale_bounds X).1
  change (P.normalizedMeasure u).map (Prod.map id g ∘ f) = _
  rw [← Measure.map_map (measurable_id.prodMap hg.measurable) hf, hpad, hlabel',
    ← Measure.map_prod_map _ _ measurable_id hg.measurable, Measure.map_id, hg.map_eq]

set_option maxHeartbeats 600000 in
theorem normalized_score_pairing (u : ℝ) (hΩ : (noise u).PosDef) :
    P.scoreContribution u =
      ∫ q, ⟪normalizedDisplacement (i := i) q.1,
        fullStandardScore X.q (X.A i) hΩ (X.emit (i,false) (normalizedLabel q.1))
          (b • normalizedNoise hΩ q.1 + Real.sqrt (1 - b ^ 2) • q.2)⟫
        ∂(P.normalizedMeasure u).prod γ := by
  let μ := P.normalizedMeasure u
  let F : NormalizedSpace X × E → E × E := fun z =>
    (X.A i z.1.1.1.1 + weakDraw X i z.1.1.1 + z.1.2 + z.2,
      X.A i z.1.1.1.1 + z.1.1.2 + z.1.2 + z.2)
  let s := Real.sqrt (1 - b ^ 2)
  let L := covarianceSqrtEquiv hΩ
  let g : E → E := fun z => L (s • z)
  have ha := (split_variance_bounds X.reg).1
  have hs : b ^ 2 = 4 * (physicalT l / ε) := Real.sq_sqrt (by positivity)
  have hs' : s ^ 2 = 1 - 4 * (physicalT l / ε) := by
    dsimp only [s]
    rw [Real.sq_sqrt (by rw [hs]; exact sub_nonneg.mpr (split_variance_bounds X.reg).2.1), hs]
  have hg : MeasurePreserving g γ
      (multivariateGaussian 0 ((1 - 4 * (physicalT l / ε)) • noise u)) := by
    rw [← hs']
    exact measurePreserving_covariance_scale hΩ (Real.sqrt_nonneg _)
  have hA : Measurable (X.A i) := measurable_of_finite _
  have hw := measurable_weakDraw X i
  have hF : Measurable F := by unfold F; fun_prop
  have hscore : Continuous (scorePairing X.q (X.A i) (noise u)) := by
    unfold scorePairing
    apply continuous_finsetSum
    intro j _
    exact (((PiLp.continuous_apply 2 _ j).comp (continuous_fst.sub continuous_snd)).mul
      ((continuous_score (X.A i) hΩ X.hq.1 X.hq.2 j).comp continuous_snd))
  change (∫ z, scorePairing X.q (X.A i) (noise u) z
      ∂(μ.prod (multivariateGaussian 0 ((1 - 4 * (physicalT l / ε)) • noise u))).map F) = _
  rw [← hg.map_eq, ← Measure.map_id (μ := μ),
    Measure.map_prod_map _ _ measurable_id hg.measurable,
    Measure.map_map hF (measurable_id.prodMap hg.measurable),
    integral_map (hF.comp (measurable_id.prodMap hg.measurable)).aemeasurable
      hscore.aestronglyMeasurable]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  have hY : L (b • normalizedNoise hΩ z.1) = z.1.1.2 + z.1.2 := by
    change L (b • (b⁻¹ • L.symm (z.1.1.2 + z.1.2))) = _
    rw [smul_smul, mul_inv_cancel₀ (normalized_scale_bounds X).1.ne', one_smul,
      ContinuousLinearEquiv.apply_symm_apply]
  have hD : (F (z.1, g z.2)).1 - (F (z.1, g z.2)).2 =
      normalizedDisplacement (i := i) z.1 := by
    dsimp only [F, normalizedDisplacement]
    abel
  have hG : (F (z.1, g z.2)).2 = X.emit (i,false) (normalizedLabel z.1) +
      L (b • normalizedNoise hΩ z.1 + s • z.2) := by
    rw [map_add, hY]
    change X.A i z.1.1.1.1 + z.1.1.2 + z.1.2 + g z.2 = _
    simp only [Experiment.A, normalizedLabel, g, add_assoc]
  change scorePairing X.q (X.A i) (noise u) (F (z.1, g z.2)) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change (∑ j, ((F (z.1, g z.2)).1 - (F (z.1, g z.2)).2).ofLp j *
    score X.q (X.A i) (noise u) (F (z.1, g z.2)).2 j) = _
  rw [hD, hG]
  rfl

end Pair
end Networks.HeatReplace
