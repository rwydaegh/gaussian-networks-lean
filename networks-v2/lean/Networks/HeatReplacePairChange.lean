import Networks.HeatReplacePair
import Networks.HeatReplaceLowMoment

/-! Change the reference Gaussian in the centered low spectral pairing. -/

noncomputable section

open scoped BigOperators Classical InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Networks.HeatReplace.Pair

open MeasureTheory ProbabilityTheory Heat HeatFlow Letters.Channel Matrix CoreScore Lupin
open LupinDiscrete Posterior
open HeatPosterior (marginal_nonneg marginal_sum)

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    {X : Experiment V n Δ ε l T} {i : V} {C : ℝ} (P : Pair X i C)

local notation "E" => Space n
local notation "A₀" => Alphabet X.S (i, false)
local notation "obs" => (fun x : X.Atom => x (i, false))
local notation "p₀" => marginal obs X.q

private theorem integral_of_label (f : A₀ → ℝ) :
    (∫ z, f (z.1.1 (i, false)) ∂P.η) = ∑ b, p₀ b * f b := by
  have ho : Measurable (obs : X.Atom → A₀) := measurable_of_finite _
  have hw : Measurable (fun z : PairSpace X => z.1.1) :=
    measurable_fst.comp measurable_fst
  have hml : Measurable (fun z : PairSpace X => z.1.1 (i, false)) := ho.comp hw
  have hlabel : P.η.map (fun z => z.1.1 (i, false)) = (law X.q).map obs := by
    rw [← P.atom_law, Measure.map_map ho hw]
    rfl
  let : IsProbabilityMeasure (law X.q) := law_probability X.hq
  let : IsProbabilityMeasure ((law X.q).map obs) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).2 inferInstance
  rw [← integral_map hml.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    hlabel, integral_fintype (Integrable.of_finite : Integrable f ((law X.q).map obs))]
  have hm : mass ((law X.q).map obs) = p₀ := by
    rw [mass_map _ ho, mass_law X.hq.1]
  change (∑ b, mass ((law X.q).map obs) b * f b) = _
  rw [hm]

/-- Substituting the independent Gaussian in both the displacement and the
centered low score coefficient costs one factor of the coupling distance. -/
theorem centeredLow_change_le (hC : 0 ≤ C) {M : A₀ → CovMatrix n}
    (hM : ∀ b, (M b).IsHermitian) {j : ℝ}
    (henergy : (∑ b, p₀ b * froSq (M b)) ≤ 2 * j) :
    let a := physicalT l / ε
    let h := 1 + Real.sqrt (j / X.Fstar i)
    let B := centeredLow p₀ h hM
    |(∫ z, ⟪weakDraw X i z.1 - z.2,
          (B (z.1.1 (i, false))).toEuclideanLin z.2⟫_ℝ ∂P.η) -
        (∫ z, ⟪weakDraw X i z.1 - z.1.2.2,
          (B (z.1.1 (i, false))).toEuclideanLin z.1.2.2⟫_ℝ ∂P.η)| ≤
      (4 * (1 + Real.sqrt (12 * C))) *
        (Real.sqrt (a * X.D i) * (Real.sqrt (a * j) + h * Real.sqrt (ε * X.Fstar i))) := by
  intro a h B
  let label : PairSpace X → A₀ := fun z => z.1.1 (i, false)
  let G : PairSpace X → E := fun z => z.1.2.2
  let G' : PairSpace X → E := Prod.snd
  let δ : PairSpace X → E := fun z => weakDraw X i z.1 - G z
  let δ' : PairSpace X → E := fun z => weakDraw X i z.1 - G' z
  let Q : PairSpace X → E →L[ℝ] E := fun z =>
    (B (label z)).toEuclideanLin.toContinuousLinearMap
  have hlabel : Measurable label := (measurable_pi_apply _).comp
    (measurable_fst.comp measurable_fst)
  have hG : Measurable G := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hG' : Measurable G' := measurable_snd
  have hδ : Measurable δ := ((measurable_weakDraw X i).comp measurable_fst).sub hG
  have ha : 0 ≤ a := (split_variance_bounds X.reg).1.le
  have hh : 0 ≤ h := add_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hk : 0 ≤ 2 * h := mul_nonneg (by norm_num) hh
  have hp₀ : ∀ b, 0 ≤ p₀ b := marginal_nonneg X.hq.1 obs
  have hp₁ : ∑ b, p₀ b = 1 := (marginal_sum X.q obs).trans X.hq.2
  have hB (b : A₀) : ‖B b‖ ≤ 2 * h := norm_centeredLow_le hM hp₀ hp₁ hh b
  have hQ : AEStronglyMeasurable Q P.η :=
    ((measurable_of_finite (fun b => (B b).toEuclideanLin.toContinuousLinearMap)).comp
      hlabel).aestronglyMeasurable
  have hQnorm : ∀ᵐ z ∂P.η, ‖Q z‖ ≤ 2 * h := by
    refine ae_of_all _ fun z => ContinuousLinearMap.opNorm_le_bound _ hk fun y => ?_
    exact ((B (label z)).l2_opNorm_mulVec y).trans
      (mul_le_mul_of_nonneg_right (hB (label z)) (norm_nonneg y))
  have hG₂ : MemLp G 2 P.η :=
    IsGaussian.memLp_two_id.comp_measurePreserving ⟨hG, P.original_marginal⟩
  have hG'₂ : MemLp G' 2 P.η :=
    IsGaussian.memLp_two_id.comp_measurePreserving ⟨hG', P.reference_marginal⟩
  have hδ₂ : MemLp δ 2 P.η :=
    (memLp_two_iff_integrable_sq_norm hδ.aestronglyMeasurable).2 P.originalCost.1
  have hchange : ∀ᵐ z ∂P.η, δ' z - δ z = G z - G' z :=
    ae_of_all _ fun z => by dsimp only [δ', δ]; abel
  have hbound := abs_integral_coupling_change_le hQ hk hQnorm hδ₂ hG₂ hG'₂ hchange
  have hover : P.η.map label = (law X.q).map obs := by
    have hω : Measurable (fun z : PairSpace X => z.1.1) :=
      measurable_fst.comp measurable_fst
    rw [← P.atom_law, Measure.map_map (measurable_of_finite obs) hω]
    rfl
  have hprod : P.η.map (fun z => (label z, G' z)) =
      (P.η.map label).prod (multivariateGaussian 0 (smallCov X i)) := by
    rw [hover]
    exact P.reference
  have hR : (smallCov X i).PosDef := (padding_bounds X i (u := 0) le_rfl).1
  have hRcap : ((2 * a) • (1 : CovMatrix n) - smallCov X i).PosSemidef :=
    Matrix.le_iff.mp (padding_bounds X i (u := 0) le_rfl).2.1
  have hQG := secondMoment_finiteMatrix_gaussian_le B hlabel hG' hR.posSemidef hRcap hprod hB
  have hQG' : secondMoment P.η (fun z => Q z (G' z)) ≤ 4 * (a * j) := by
    calc
      _ ≤ (2 * a) * (∫ z, froSq (B (label z)) ∂P.η) := hQG
      _ ≤ (2 * a) * (2 * j) := by
        rw [show (∫ z, froSq (B (label z)) ∂P.η) = ∑ b, p₀ b * froSq (B b) from
          P.integral_of_label (fun b => froSq (B b))]
        exact mul_le_mul_of_nonneg_left
          ((weighted_froSq_centeredLow_le (h := h) hM hp₀ hp₁).trans henergy)
          (mul_nonneg (by norm_num) ha)
      _ = _ := by ring
  have hsqrt4 (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hrootQ : secondMomentRoot P.η (fun z => Q z (G' z)) ≤ 2 * Real.sqrt (a * j) :=
    (Real.sqrt_le_sqrt hQG').trans_eq (hsqrt4 _)
  have hrootG : secondMomentRoot P.η (fun z => G z - G' z) ≤ 2 * Real.sqrt (a * X.D i) :=
    (Real.sqrt_le_sqrt P.changeCost).trans_eq (hsqrt4 _)
  have hrootδ : secondMomentRoot P.η δ ≤
      Real.sqrt (12 * C) * Real.sqrt (ε * X.Fstar i) := by
    apply (Real.sqrt_le_sqrt P.originalCost.2).trans_eq
    rw [mul_assoc, Real.sqrt_mul (mul_nonneg (by norm_num) hC)]
  refine hbound.trans ?_
  calc
    _ ≤ (2 * Real.sqrt (a * X.D i)) *
        (2 * Real.sqrt (a * j) + (2 * h) * (Real.sqrt (12 * C) * Real.sqrt (ε * X.Fstar i))) := by
      exact mul_le_mul hrootG (add_le_add hrootQ (mul_le_mul_of_nonneg_left hrootδ hk))
        (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hk (Real.sqrt_nonneg _))) (by positivity)
    _ = 4 * (Real.sqrt (a * X.D i) *
        (Real.sqrt (a * j) + Real.sqrt (12 * C) * (h * Real.sqrt (ε * X.Fstar i)))) := by ring
    _ ≤ 4 * (Real.sqrt (a * X.D i) *
        ((1 + Real.sqrt (12 * C)) * (Real.sqrt (a * j) + h * Real.sqrt (ε * X.Fstar i)))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      nlinarith only [mul_nonneg (Real.sqrt_nonneg (12 * C)) (Real.sqrt_nonneg (a * j)),
        mul_nonneg hh (Real.sqrt_nonneg (ε * X.Fstar i))]
    _ = _ := by ring

end Networks.HeatReplace.Pair
