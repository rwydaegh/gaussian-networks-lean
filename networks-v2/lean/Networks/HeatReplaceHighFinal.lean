import Networks.HeatReplaceProjected
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Projected displacement in the final conditional Gaussian coupling. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Matrix Letters.Channel
open scoped ENNReal RealInnerProductSpace

variable {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
  [Fintype J] [MeasurableSingletonClass J] {n : ℕ}

local notation "E" => Space n
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/-- A Hermitian idempotent is contractive in the Euclidean norm. -/
theorem matrix_projection_norm_le {P : M} (hP : P.IsHermitian) (hPP : P * P = P) (x : E) :
    ‖P.toEuclideanLin x‖ ≤ ‖x‖ := by
  apply projection_norm_le P.toEuclideanLin.toContinuousLinearMap ?_ ?_ x
  · exact isSymmetric_toEuclideanLin_iff.mpr hP
  · intro y
    have e := congrArg (fun Q : M => Q.toEuclideanLin y) hPP
    simpa only [LinearMap.coe_toContinuousLinearMap', toEuclideanLin, toLpLin_mul_same,
      LinearMap.comp_apply] using e

set_option maxHeartbeats 600000 in
/-- Apply a measurable family of projections selected by a finite label. -/
theorem measurable_projected (P : J → M) {A : Ω → J} {X : Ω → E}
    (hA : Measurable A) (hX : Measurable X) :
    Measurable (fun ω => (P (A ω)).toEuclideanLin (X ω)) := by
  let f : J × E → E := fun z => (P z.1).toEuclideanLin z.2
  have hf (j : J) : Measurable (fun x : E => f (j, x)) := by
    change Measurable (P j).toEuclideanLin
    exact (P j).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hm := measurable_from_prod_countable_right hf
  change Measurable (f ∘ fun ω => (A ω, X ω))
  exact hm.comp (hA.prodMk hX)

/-- Projection by a finite label preserves square integrability. -/
theorem memLp_projected {μ : Measure Ω} (P : J → M)
    (hP : ∀ j, (P j).IsHermitian) (hPP : ∀ j, P j * P j = P j)
    {A : Ω → J} {X : Ω → E} (hA : Measurable A) (hX : Measurable X)
    (hX₂ : MemLp X 2 μ) : MemLp (fun ω => (P (A ω)).toEuclideanLin (X ω)) 2 μ :=
  hX₂.of_le (measurable_projected P hA hX).aestronglyMeasurable
    (ae_of_all _ fun ω => matrix_projection_norm_le (hP (A ω)) (hPP (A ω)) (X ω))

omit [Fintype J] [MeasurableSingletonClass J] in
/-- The second coordinate of a product marginal has its specified law. -/
theorem map_right_of_joint_prod {μ : Measure Ω} {ν : Measure J} [IsProbabilityMeasure ν]
    {A : Ω → J} {X : Ω → E} (hA : Measurable A) (hX : Measurable X)
    {ρ : Measure E} [SFinite ρ]
    (hprod : μ.map (fun ω => (A ω, X ω)) = ν.prod ρ) : μ.map X = ρ := by
  have hh := congrArg (Measure.map Prod.snd) hprod
  rw [Measure.map_map measurable_snd (hA.prodMk hX), Measure.map_snd_prod, measure_univ, one_smul] at hh
  exact hh

/-- Projected energy of independent centered Gaussian noise, averaged over
the label law. -/
theorem projected_secondMoment_gaussian_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : J → M) (hP : ∀ j, (P j).IsHermitian) (hPP : ∀ j, P j * P j = P j)
    {A : Ω → J} {X : Ω → E} (hA : Measurable A) (hX : Measurable X)
    {C : M} (hC : C.PosSemidef)
    (hprod : μ.map (fun ω => (A ω, X ω)) = (μ.map A).prod (multivariateGaussian 0 C)) :
    secondMoment μ (fun ω => (P (A ω)).toEuclideanLin (X ω)) =
      ∫ j, (P j * C).trace ∂μ.map A := by
  let ρ := multivariateGaussian (0 : E) C
  have h₂ : MemLp (fun z : J × E => z.2) 2 ((μ.map A).prod ρ) :=
    (IsGaussian.memLp_two_id (μ := ρ)).comp_snd (μ.map A)
  have hQ₂ := memLp_projected P hP hPP measurable_fst measurable_snd h₂
  have hm := measurable_projected P (Ω := J × E) measurable_fst measurable_snd
  unfold secondMoment
  have h := integral_map (hA.prodMk hX).aemeasurable (hm.norm.pow_const 2).aestronglyMeasurable
    (μ := μ)
  rw [hprod] at h
  rw [← h, integral_prod _ ((memLp_two_iff_integrable_sq_norm hQ₂.aestronglyMeasurable).mp hQ₂)]
  congr 1
  funext j
  change secondMoment ρ (P j).toEuclideanLin = (P j * C).trace
  rw [gaussian_linear_secondMoment (P j) hC, (hP j).eq, hPP j]

/-- A Gaussian covariance cap bounds projected energy by the cap times the
expected rank. -/
theorem projected_secondMoment_gaussian_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : J → M) (hP : ∀ j, (P j).IsHermitian) (hPP : ∀ j, P j * P j = P j)
    {A : Ω → J} {X : Ω → E} (hA : Measurable A) (hX : Measurable X)
    {C : M} (hC : C.PosSemidef) {k : ℝ} (hk : (k • 1 - C).PosSemidef)
    (hprod : μ.map (fun ω => (A ω, X ω)) = (μ.map A).prod (multivariateGaussian 0 C)) :
    secondMoment μ (fun ω => (P (A ω)).toEuclideanLin (X ω)) ≤
      k * ∫ j, (P j).trace ∂μ.map A := by
  rw [projected_secondMoment_gaussian_eq P hP hPP hA hX hC hprod, ← integral_const_mul]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro j
  have hj := gaussian_linear_secondMoment_le (P j) hC hk
  rw [gaussian_linear_secondMoment (P j) hC, (hP j).eq, hPP j] at hj
  exact hj

/-- An isotropic Gaussian contributes exactly its variance times the
expected rank. -/
theorem projected_secondMoment_isotropic {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : J → M) (hP : ∀ j, (P j).IsHermitian) (hPP : ∀ j, P j * P j = P j)
    {A : Ω → J} {X : Ω → E} (hA : Measurable A) (hX : Measurable X)
    {a : ℝ} (ha : 0 ≤ a)
    (hprod : μ.map (fun ω => (A ω, X ω)) = (μ.map A).prod
      (multivariateGaussian 0 (a • (1 : M)))) :
    secondMoment μ (fun ω => (P (A ω)).toEuclideanLin (X ω)) =
      a * ∫ j, (P j).trace ∂μ.map A := by
  rw [projected_secondMoment_gaussian_eq P hP hPP hA hX (Matrix.PosSemidef.one.smul ha) hprod]
  simp_rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, integral_const_mul]

/-- The final displacement combines projected signal energy and projected
energies of the two Gaussian noises. -/
theorem projected_replacement_displacement_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : J → M) (hP : ∀ j, (P j).IsHermitian) (hPP : ∀ j, P j * P j = P j)
    {A : Ω → J} {L Z G : Ω → E} (hA : Measurable A) (hL : Measurable L)
    (hZ : Measurable Z) (hG : Measurable G) (hL₂ : MemLp L 2 μ)
    {a t signal : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    {C : M} (hC : C.PosSemidef) (hcap : ((2 * a) • 1 - C).PosSemidef)
    (hnoise : μ.map (fun ω => (A ω, Z ω)) = (μ.map A).prod
      (multivariateGaussian 0 (a • (1 : M))))
    (href : μ.map (fun ω => (A ω, G ω)) = (μ.map A).prod (multivariateGaussian 0 C))
    (henergy : t * secondMoment μ (fun ω => (P (A ω)).toEuclideanLin (L ω)) ≤ signal) :
    secondMoment μ (fun ω => (P (A ω)).toEuclideanLin (Real.sqrt t • L ω + Z ω - G ω)) ≤
      3 * signal + 9 * a * ∫ j, (P j).trace ∂μ.map A := by
  have hZ₂ : MemLp Z 2 μ := by
    have hz : μ.map Z = multivariateGaussian 0 (a • (1 : M)) :=
      map_right_of_joint_prod hA hZ hnoise
    have h := IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : E) (a • (1 : M)))
    rw [← hz] at h
    exact h.comp_of_map hZ.aemeasurable
  have hG₂ : MemLp G 2 μ := by
    have hg : μ.map G = multivariateGaussian 0 C := map_right_of_joint_prod hA hG href
    have h := IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : E) C)
    rw [← hg] at h
    exact h.comp_of_map hG.aemeasurable
  have hδ := projected_displacement_le (fun ω => (P (A ω)).toEuclideanLin.toContinuousLinearMap) L Z G ht
    (memLp_projected P hP hPP hA hL hL₂) (memLp_projected P hP hPP hA hZ hZ₂)
    (memLp_projected P hP hPP hA hG hG₂)
  have hZN := projected_secondMoment_isotropic P hP hPP hA hZ ha hnoise
  have hGN := projected_secondMoment_gaussian_le P hP hPP hA hG hC hcap href
  change secondMoment μ (fun ω => (P (A ω)).toEuclideanLin (Real.sqrt t • L ω + Z ω - G ω)) ≤
    3 * (t * secondMoment μ (fun ω => (P (A ω)).toEuclideanLin (L ω)) +
      secondMoment μ (fun ω => (P (A ω)).toEuclideanLin (Z ω)) +
      secondMoment μ (fun ω => (P (A ω)).toEuclideanLin (G ω))) at hδ
  linarith only [hδ, hZN, hGN, henergy]

omit [Fintype J] [MeasurableSingletonClass J] in
/-- The copy label and any variable on the original experiment have product
law on the independent extension. -/
theorem independent_copy_joint {μ : Measure Ω} [SFinite μ] (ν : Measure J) [SFinite ν]
    {X : Ω → E} (hX : Measurable X) :
    (μ.prod ν).map (fun ω : Ω × J => (ω.2, X ω.1)) = ν.prod (μ.map X) := by
  have hmap : Measurable (Prod.map (id : J → J) X) := measurable_id.prodMap hX
  rw [show (fun ω : Ω × J => (ω.2, X ω.1)) = Prod.map id X ∘ Prod.swap from rfl,
    ← Measure.map_map hmap measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map ν μ measurable_id hX, Measure.map_id]

/-- The same projected displacement bound for a label sampled independently
of the final coupling. -/
theorem projected_replacement_displacement_independent_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Measure J) [IsProbabilityMeasure ν]
    (P : J → M) (hP : ∀ j, (P j).IsHermitian) (hPP : ∀ j, P j * P j = P j)
    {L Z G : Ω → E} (hL : Measurable L) (hZ : Measurable Z) (hG : Measurable G)
    (hL₂ : MemLp L 2 μ) {a t signal : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    {C : M} (hC : C.PosSemidef) (hcap : ((2 * a) • 1 - C).PosSemidef)
    (hnoise : μ.map Z = multivariateGaussian 0 (a • (1 : M)))
    (href : μ.map G = multivariateGaussian 0 C)
    (henergy : t * secondMoment (μ.prod ν)
      (fun ω => (P ω.2).toEuclideanLin (L ω.1)) ≤ signal) :
    secondMoment (μ.prod ν)
      (fun ω => (P ω.2).toEuclideanLin (Real.sqrt t • L ω.1 + Z ω.1 - G ω.1)) ≤
      3 * signal + 9 * a * ∫ j, (P j).trace ∂ν := by
  have hlabel : (μ.prod ν).map Prod.snd = ν := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hNZ := independent_copy_joint (μ := μ) ν hZ
  have hNG := independent_copy_joint (μ := μ) ν hG
  have h := projected_replacement_displacement_le P hP hPP measurable_snd
    (hL.comp measurable_fst) (hZ.comp measurable_fst) (hG.comp measurable_fst)
    (hL₂.comp_fst ν) ha ht hC hcap
    (by simpa only [Function.comp_apply, hlabel, hnoise] using hNZ)
    (by simpa only [Function.comp_apply, hlabel, href] using hNG) henergy
  rwa [hlabel] at h

end Networks.HeatReplace
