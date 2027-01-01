import Networks.HeatTransportEntropy
import Networks.HeatTransportFisher
import Networks.HeatDensityMoments
import Six.HeatBlocksLaw

/-! Identification of the fixed-basis heat entropy with the channel density. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open scoped BigOperators

namespace Networks.HeatTransport

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

set_option maxHeartbeats 800000 in
private theorem pdf_eq_mixtureDensity_one (q : Letters.Entropy.Law Ω) (X : Ω → Space n) :
    Letters.Entropy.pdf q X = Heat.mixtureDensity q.prob X (1 : Cov n) := by
  funext y
  unfold Letters.Entropy.pdf Letters.Score.density Heat.mixtureDensity
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold Letters.Score.component Letters.Entropy.weight Heat.gaussianDensity Heat.gaussianNormalizer
  have hnorm (x : Space n) : Heat.quadratic (1 : Cov n) x = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Heat.quadratic, Matrix.one_mulVec, dotProduct, pow_two]
  have hinv : (1 : Cov n)⁻¹ = 1 := by simp
  simp only [hinv, Matrix.det_one, mul_one, hnorm]
  rw [show -(2 : ℝ)⁻¹ * ‖y - X ω‖ ^ 2 = -(‖y - X ω‖ ^ 2) / 2 by ring]
  change q.prob ω / (Real.pi / (2 : ℝ)⁻¹) ^ ((Module.finrank ℝ (Space n) : ℝ) / 2) *
      Real.exp (-(‖y - X ω‖ ^ 2) / 2) =
    q.prob ω * ((Real.sqrt ((2 * Real.pi) ^ n))⁻¹ * Real.exp (-(‖y - X ω‖ ^ 2) / 2))
  rw [finrank_euclideanSpace_fin, show Real.pi / (2 : ℝ)⁻¹ = 2 * Real.pi by ring,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity : 0 ≤ (2 * Real.pi)),
    div_eq_mul_inv]
  ring_nf

private theorem toEuclideanLin_diagonal (a : Fin n → ℝ) (x : Space n) :
    (Matrix.diagonal a).toEuclideanLin x =
      Six.FineRotation.diag (EuclideanSpace.basisFun (Fin n) ℝ) a x := by
  ext i
  rw [← EuclideanSpace.basisFun_inner (Fin n) ℝ (Six.FineRotation.diag
    (EuclideanSpace.basisFun (Fin n) ℝ) a x) i, Six.FineRotation.diag_inner,
    EuclideanSpace.basisFun_inner]
  change (Matrix.diagonal a *ᵥ fun j => x j) i = _
  rw [Matrix.mulVec_diagonal]

set_option maxHeartbeats 800000 in
/-- The diagonal heat entropy already formalized in Six is the physical
Gaussian-mixture entropy in channel coordinates. -/
theorem h0_eq_diagonalHeat (q : Letters.Entropy.Law Ω) (X : Ω → Space n)
    (S : Fin n → ℝ) (hS : ∀ i, 0 < S i) :
    Heat.h0 (Heat.mixtureDensity q.prob X (Matrix.diagonal S)) =
      Six.HeatBlocks.H (EuclideanSpace.basisFun (Fin n) ℝ) q X S := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let A : Cov n := Matrix.diagonal (fun i => Real.sqrt (S i))
  let Y := Six.FineDiagonal.centers e X S
  have hd : A.det = ∏ i, Real.sqrt (S i) := Matrix.det_diagonal
  have hdpos : 0 < A.det := by
    rw [hd]
    exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hS i)
  have hc : pushCov A (1 : Cov n) = Matrix.diagonal S := by
    unfold A pushCov
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hS i).le
  have hY : (fun ω => A.toEuclideanLin (Y ω)) = X := by
    funext ω
    change (Matrix.diagonal (fun i => Real.sqrt (S i))).toEuclideanLin (Y ω) = X ω
    rw [toEuclideanLin_diagonal]
    exact Six.HeatBlocks.rootMap_inv e S hS (X ω)
  have hm : (∫ y, Heat.mixtureDensity q.prob Y (1 : Cov n) y) = 1 := by
    rw [← pdf_eq_mixtureDensity_one]
    exact Letters.Entropy.integral_pdf q Y
  have hInt : Integrable (fun y => Heat.mixtureDensity q.prob Y (1 : Cov n) y *
      -Real.log (Heat.mixtureDensity q.prob Y (1 : Cov n) y)) := by
    simp_rw [← pdf_eq_mixtureDensity_one]
    exact Letters.Entropy.integrable_pdf_loss q Y Y
  have hl : 2 * Real.log |A.det| = ∑ i, Real.log (S i) := by
    rw [abs_of_pos hdpos, hd, Real.log_prod
      (fun i _ => (Real.sqrt_pos.mpr (hS i)).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_sqrt (hS i).le]
    ring
  conv_lhs => rw [← hc, ← hY]
  rw [h0_pushCov Y hdpos.ne' Matrix.PosDef.one q.nonneg q.total hm hInt, hl]
  rw [Heat.h0, ← pdf_eq_mixtureDensity_one]
  change _ = 2 * Letters.Entropy.entropy q Y + _ -
    (Module.finrank ℝ (Space n) : ℝ) * (1 + Real.log (2 * Real.pi))
  unfold Letters.Entropy.entropy Letters.Entropy.loss
  rw [finrank_euclideanSpace_fin, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp]
  ring

/-- The diagonal heat Fisher term is a diagonal entry of the physical Fisher
matrix. -/
theorem fisher_eq_diagonalHeat {Ω : Type} [Fintype Ω] (q : Letters.Entropy.Law Ω) (X : Ω → Space n)
    (S : Fin n → ℝ) (hS : ∀ i, 0 < S i) (i : Fin n) :
    HeatFlow.fisher q.prob X (Matrix.diagonal S) i i =
      Six.HeatBlocks.F (EuclideanSpace.basisFun (Fin n) ℝ) q X S i := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let H := Matrix.diagonal S
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let T (ω : Ω) (z : Space n) := X ω + Six.HeatBlocks.rootMap e S z
  let g (y : Space n) := (HeatFlow.score q.prob X H y i)^2
  have hH : H.PosDef := Matrix.posDef_diagonal_iff.mpr hS
  have hdiag (y : Space n) : Six.FineRotation.diag e S y = H.toEuclideanLin y :=
    (toEuclideanLin_diagonal S y).symm
  have hscore (y : Space n) :
      HeatFlow.score q.prob X H y i =
        (Six.HeatBlocks.inverseRoot e S
          (Letters.ShiftLaw.score q (Six.FineDiagonal.centers e X S)
            (Six.HeatBlocks.inverseRoot e S y))) i := by
    rw [Heat.diagonalNegScore_eq_posterior e q X S hH hS hdiag]
    exact Heat.score_eq_posterior X hH q.nonneg q.total y i
  have hcomponent (ω : Ω) (z : Space n) :
      HeatFlow.score q.prob X H (T ω z) i = Six.HeatBlocks.component e q X S i ω z := by
    rw [hscore]
    have hT : Six.HeatBlocks.inverseRoot e S (T ω z) =
        Six.FineDiagonal.centers e X S ω + z := by
      unfold T
      rw [map_add, Six.HeatBlocks.inv_rootMap e S hS]
      rfl
    rw [hT]
    unfold Six.HeatBlocks.component Six.HeatBlocks.axis Six.HeatBlocks.inverseRoot e
    rw [← EuclideanSpace.basisFun_inner (Fin n) ℝ _ i, Six.FineRotation.diag_inner]
  have hTmeas (ω : Ω) : Measurable (T ω) := by
    unfold T
    fun_prop
  have hmap (ω : Ω) : (stdGaussian (Space n)).map (T ω) = multivariateGaussian (X ω) H := by
    change (stdGaussian (Space n)).map ((fun z => X ω + z) ∘ Six.HeatBlocks.rootMap e S) = _
    rw [← Measure.map_map (measurable_const_add (X ω)) (Six.HeatBlocks.rootMap e S).continuous.measurable,
      ← Six.HeatBlocks.gaussian,
      Heat.gaussian_eq_multivariateGaussian_of_diag e S hH.posSemidef (fun j => (hS j).le) hdiag,
      Heat.map_add_multivariateGaussian_zero]
  have hg : Measurable g := by
    have hc : Measurable (Heat.gaussianDensity H) :=
      (Heat.contDiff_gaussianDensity H 0).continuous.measurable
    have hm : Measurable (Heat.mixtureDensity q.prob X H) :=
      (Heat.contDiff_mixtureDensity q.prob X H 0).continuous.measurable
    have hh (ω : Ω) : Measurable
        (fun y : Space n => HeatFlow.componentScore H (y - X ω) i) := by
      unfold HeatFlow.componentScore Matrix.mulVec dotProduct
      fun_prop
    unfold g HeatFlow.score HeatFlow.pdfGrad
    fun_prop
  have hi (ω : Ω) : Integrable g (multivariateGaussian (X ω) H) := by
    rw [← hmap]
    refine (integrable_map_measure hg.aestronglyMeasurable (hTmeas ω).aemeasurable).mpr ?_
    have hp := (Six.HeatBlocks.component_lp e q X S i ω).integrable_sq
    simpa only [Function.comp_def, g, hcomponent] using hp
  have hInt := (Heat.mixtureDensity_integrate q.prob X hH g hi).2
  unfold HeatFlow.fisher Six.HeatBlocks.F
  simp_rw [mul_assoc, ← sq]
  change (∫ y, Heat.mixtureDensity q.prob X H y * g y) = _
  rw [hInt]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← hmap, integral_map (hTmeas ω).aemeasurable hg.aestronglyMeasurable]
  simp only [g, hcomponent]
  rfl

/-- The actual entropy derivative when the changing noise covariance is
diagonal in the channel basis. -/
theorem hasDerivAt_h0_diagonal {Ω : Type} [Fintype Ω] (q : Letters.Entropy.Law Ω) (X : Ω → Space n)
    (T : ℝ → Fin n → ℝ) (d : Fin n → ℝ) (u : ℝ)
    (hd : ∀ i, HasDerivAt (fun r => T r i) (d i) u) (hpos : ∀ i, 0 < T u i) :
    HasDerivAt (fun r => Heat.h0 (Heat.mixtureDensity q.prob X (Matrix.diagonal (T r))))
      (∑ i, d i * HeatFlow.fisher q.prob X (Matrix.diagonal (T u)) i i) u := by
  simp_rw [fisher_eq_diagonalHeat q X (T u) hpos]
  apply HasDerivAt.congr_of_eventuallyEq
    (Six.HeatBlocks.H_derivative (EuclideanSpace.basisFun (Fin n) ℝ) q X hd hpos)
  have hP : ∀ᶠ r in 𝓝 u, ∀ i, 0 < T r i := by
    rw [Filter.eventually_all]
    intro i
    exact (hd i).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (show T u i ∈ Ioi (0 : ℝ) from hpos i))
  filter_upwards [hP] with r hr
  exact h0_eq_diagonalHeat q X (T r) hr

end Networks.HeatTransport
