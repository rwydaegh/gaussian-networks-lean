import Networks.HeatFaintMarginal
import Networks.HeatShiftJoint
import Networks.HeatSplitLaw

/-!
The forward pair retains B with three units of independent noise.
Adding the second coordinate A + G₁ gives a first marginal with four
units of noise and the original joint weights on A and B.
-/

noncomputable section

namespace Networks.Heat.Split

open Letters.Channel MeasureTheory ProbabilityTheory
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal

variable {n : ℕ} {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {p : Ω → ℝ}

/-- The joint law of (A + B + G₁ + G₃, B + G₃). -/
def forward (p : Ω → ℝ) (A B : Ω → Space n) : Measure (Space n × Space n) :=
  (smoothFirst (multivariateGaussian (0 : Space n) ((3 : ℝ) • 1))
    (((LupinDiscrete.law p).prod (stdGaussian (Space n))).map
      (fun ω => (B ω.1, A ω.1 + ω.2)))).map (fun z => (z.1 + z.2, z.1))

omit [MeasurableSingletonClass Ω] in
instance forward_finite (p : Ω → ℝ) (A B : Ω → Space n) :
    IsFiniteMeasure (forward p A B) := by
  let : IsFiniteMeasure (LupinDiscrete.law p) := by
    constructor
    simp only [LupinDiscrete.law, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  rw [forward, smoothFirst_eq_map_prod]
  infer_instance

private theorem pair_probability (hp : p ∈ Posterior.simplex Ω) (A B : Ω → Space n) :
    IsProbabilityMeasure (((LupinDiscrete.law p).prod (stdGaussian (Space n))).map
      (fun ω => (B ω.1, A ω.1 + ω.2))) := by
  have hA : Measurable A := measurable_of_finite _
  have hB : Measurable B := measurable_of_finite _
  have h : Measurable (fun ω : Ω × Space n => (B ω.1, A ω.1 + ω.2)) := by fun_prop
  let : IsProbabilityMeasure (LupinDiscrete.law p) := LupinDiscrete.law_probability hp
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance

theorem forward_probability (hp : p ∈ Posterior.simplex Ω) (A B : Ω → Space n) :
    IsProbabilityMeasure (forward p A B) := by
  have h : Measurable (fun z : Space n × Space n => (z.1 + z.2, z.1)) := by fun_prop
  let := pair_probability hp A B
  unfold forward
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance

private theorem smoothFirst_add_fst (Γ : Measure (Space n)) [IsProbabilityMeasure Γ]
    (J : Measure (Space n × Space n)) [IsProbabilityMeasure J] :
    ((smoothFirst Γ J).map (fun z => (z.1 + z.2, z.1))).fst =
      addNoise Γ (J.map (fun z => z.1 + z.2)) := by
  have ha : Measurable (fun z : Space n × Space n => z.1 + z.2) := by fun_prop
  have : IsProbabilityMeasure (J.map (fun z => z.1 + z.2)) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  have he := Measure.map_prod_map J Γ ha (measurable_id : Measurable (id : Space n → Space n))
  rw [Measure.map_id] at he
  rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop), smoothFirst_eq_map_prod,
    addNoise_eq_map_prod, he, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  exact add_right_comm _ _ _

private theorem pair_sum_law (hp : p ∈ Posterior.simplex Ω) (A B : Ω → Space n) :
    ((((LupinDiscrete.law p).prod (stdGaussian (Space n))).map
      (fun ω => (B ω.1, A ω.1 + ω.2))).map (fun z => z.1 + z.2)) =
      densityMeasure (mixtureDensity p (fun ω => A ω + B ω) 1) := by
  have hA : Measurable A := measurable_of_finite _
  have hB : Measurable B := measurable_of_finite _
  let : IsProbabilityMeasure (LupinDiscrete.law p) := LupinDiscrete.law_probability hp
  have hAB : Measurable (fun ω => A ω + B ω) := hA.add hB
  have he := Measure.map_prod_map (LupinDiscrete.law p) (stdGaussian (Space n))
    hAB (measurable_id : Measurable (id : Space n → Space n))
  rw [Measure.map_id] at he
  rw [← mixture_law hp, he, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  exact (add_left_comm _ _ _).trans (add_assoc _ _ _).symm

theorem forward_fst (hp : p ∈ Posterior.simplex Ω) (A B : Ω → Space n) :
    (forward p A B).fst = faintRetainedMeasure p A B := by
  let := pair_probability hp A B
  rw [forward, smoothFirst_add_fst, pair_sum_law hp]
  have h := gaussianSmooth_scaled_mixture (fun ω => A ω + B ω)
    Matrix.PosDef.one hp.1 1
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3))
  simp only [one_smul, pow_two, mul_one] at h
  rw [show (fun x : Space n => x) = id from rfl, Measure.map_id] at h
  simpa only [faintRetainedMeasure,
    show (1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • 1 = (4 : ℝ) • 1 by module] using h

end Networks.Heat.Split
