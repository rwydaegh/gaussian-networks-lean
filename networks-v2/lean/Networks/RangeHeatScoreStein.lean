import Networks.HeatFlowIntegrable

/-! Integration by parts for the score of a finite mixture, with one
component fixed. The component may have weight zero in the mixture. -/

noncomputable section
namespace Networks.HeatFlow

open MeasureTheory Letters.Channel Matrix Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Coordinate i derivative of coordinate j of the negative log gradient. -/
def scoreDerivative (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n)
    (y : Space n) (j i : Fin n) : ℝ :=
  score p X H y j * score p X H y i -
    pdfHessian p X H y i j / mixtureDensity p X H y

/-- Average with the mixture center frozen at z. -/
def meanScoreDerivative (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n)
    (z : Space n) : CovMatrix n :=
  fun j i => ∫ y, gaussianDensity H (y - z) * scoreDerivative p X H y j i

variable {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)

include hH in
theorem meanScoreDerivative_symm (z : Space n) : (meanScoreDerivative p X H z).IsHermitian := by
  ext j i
  have he (y : Space n) : pdfHessian p X H y i j = pdfHessian p X H y j i := by
    have hh : H⁻¹ j i = H⁻¹ i j := by simpa using hH.inv.isHermitian.apply i j
    simp only [pdfHessian, hh, mul_comm (componentScore H _ j) (componentScore H _ i)]
  simp only [Matrix.conjTranspose_apply, meanScoreDerivative, star_trivial, scoreDerivative, he,
    mul_comm (score p X H _ i) (score p X H _ j)]

include hH hp hp1

theorem hasDerivAt_score_slice (y : Space n) (j i : Fin n) :
    HasDerivAt (fun t => score p X H (coordinateSlice y i t) j)
      (scoreDerivative p X H y j i) (y i) := by
  have hn := (mixtureDensity_pos X hH hp hp1 y).ne'
  have hu := (hasDerivAt_pdfGrad_slice p X hH y i j).neg
  have hv := hasDerivAt_mixtureDensity_slice p X hH y i
  have hd := hu.div hv (by simpa only [coordinateSlice_self] using hn)
  convert hd using 1
  · rfl
  · simp only [scoreDerivative, score, Pi.neg_apply, coordinateSlice_self]
    field_simp
    ring

omit hp hp1 in
theorem integrable_gaussian_shift_mul {f : Space n → ℝ} (z : Space n)
    (hf : Continuous f) (hg : PolynomialGrowth f) :
    Integrable (fun y => gaussianDensity H (y - z) * f y) := by
  have h := integrable_density_mul_of_polynomialGrowth (p := fun _ : Unit => (1 : ℝ))
    (fun _ => z) hH (by simp) (by simp) hf.aestronglyMeasurable hg
  simpa only [mixtureDensity, Fintype.sum_unique, one_mul] using h

/- A singleton mixture bounds the component score at any chosen center. -/
omit hp hp1 in
theorem polynomialGrowth_shift_component (z : Space n) (i : Fin n) :
    PolynomialGrowth (fun y => componentScore H (y-z) i) := by
  let a := fun _ : Unit => (1 : ℝ)
  let Z := fun _ : Unit => z
  have he : (fun y => componentScore H (y-z) i) = (fun y => score a Z H y i) := by
    funext y
    have hn := (mixtureDensity_pos Z hH (p := a) (by simp [a]) (by simp [a]) y).ne'
    simp only [a,Z,score,pdfGrad,mixtureDensity,Fintype.sum_unique,one_mul,neg_neg] at hn ⊢
    field_simp
  rw [he]
  exact polynomialGrowth_score Z hH (by simp [a]) (by simp [a]) i

theorem integrable_component_score (z : Space n) (j : Fin n) :
    Integrable (fun y => gaussianDensity H (y - z) * score p X H y j) :=
  integrable_gaussian_shift_mul hH z (continuous_score X hH hp hp1 j)
    (polynomialGrowth_score X hH hp hp1 j)

theorem integrable_component_score_mul (z : Space n) (j i : Fin n) :
    Integrable (fun y => gaussianDensity H (y-z) * score p X H y j *
      componentScore H (y-z) i) := by
  have hc : Continuous (fun y : Space n => componentScore H (y-z) i) :=
    (continuous_componentScore H i).comp (continuous_id.sub continuous_const)
  simpa only [mul_assoc,Pi.mul_apply] using integrable_gaussian_shift_mul hH z
    ((continuous_score X hH hp hp1 j).mul hc) ((polynomialGrowth_score X hH hp hp1 j).mul
      (polynomialGrowth_shift_component hH z i))

theorem integrable_component_scoreDerivative (z : Space n) (j i : Fin n) :
    Integrable (fun y => gaussianDensity H (y-z) * scoreDerivative p X H y j i) := by
  have h1 := integrable_gaussian_shift_mul hH z
    ((continuous_score X hH hp hp1 j).mul (continuous_score X hH hp hp1 i))
    ((polynomialGrowth_score X hH hp hp1 j).mul (polynomialGrowth_score X hH hp hp1 i))
  have hc := (continuous_pdfHessian p X H i j).div
    (contDiff_mixtureDensity p X H 0).continuous (fun y => (mixtureDensity_pos X hH hp hp1 y).ne')
  have hg : PolynomialGrowth (fun y => pdfHessian p X H y i j / mixtureDensity p X H y) := by
    obtain ⟨C,hC,hb⟩ := exists_abs_pdfHessian_le X hH hp
    refine ⟨C,hC,1,fun y => ?_⟩
    have hpos := mixtureDensity_pos X hH hp hp1 y
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos,pow_one,mul_comm _ (mixtureDensity p X H y)]
    exact hb y i j
  have h2 := integrable_gaussian_shift_mul hH z hc hg
  convert h1.sub h2 using 1
  ext y
  simp only [Pi.mul_apply,Pi.div_apply,Pi.sub_apply,scoreDerivative,mul_sub]

/-- Gaussian integration by parts identifies the linear coefficient of
the score at a fixed mixture center. -/
theorem component_stein (z : Space n) (j i : Fin n) :
    (∫ y, gaussianDensity H (y - z) * score p X H y j * componentScore H (y - z) i) =
      meanScoreDerivative p X H z j i := by
  have ha := integrable_component_scoreDerivative X hH hp hp1 z j i
  have hb := integrable_component_score_mul X hH hp hp1 z j i
  have hi := integral_coordinate_derivative_eq_zero i
    (integrable_component_score X hH hp hp1 z j) (ha.sub hb) (by
      intro y
      have hd := (hasDerivAt_gaussianDensity_slice hH y z i).mul
        (hasDerivAt_score_slice X hH hp hp1 y j i)
      convert hd using 1
      simp only [Pi.sub_apply,coordinateSlice_self]
      ring)
  simp only [Pi.sub_apply] at hi
  rw [integral_sub ha hb] at hi
  exact (sub_eq_zero.mp hi).symm


theorem average_meanScoreDerivative :
    (∑ ω, p ω • meanScoreDerivative p X H (X ω)) = fisher p X H := by
  ext j i
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,fisher]
  let F (ω : Ω) (y : Space n) :=
    gaussianDensity H (y - X ω) * score p X H y j * componentScore H (y - X ω) i
  have hi (ω : Ω) (_ : ω ∈ Finset.univ) : Integrable (fun y => p ω * F ω y) :=
    (integrable_component_score_mul X hH hp hp1 (X ω) j i).const_mul (p ω)
  calc
    _ = ∑ ω, ∫ y, p ω * F ω y := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [integral_const_mul,← component_stein X hH hp hp1]
    _ = ∫ y, ∑ ω, p ω * F ω y := (integral_finsetSum _ hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [mul_right_comm,mixtureDensity_mul_score X hH hp hp1,pdfGrad,neg_neg,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω _
      unfold F
      ring

end Networks.HeatFlow

#print axioms Networks.HeatFlow.component_stein
#print axioms Networks.HeatFlow.average_meanScoreDerivative

