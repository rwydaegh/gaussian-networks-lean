import Networks.NoisyGaussianLaws

/-! Likelihood normalization against a fresh input draw. The additive output
    density is defined pointwise by convolution so normalization holds at
    every observation value. -/

noncomputable section

namespace Networks.NoisyGaussian

open MeasureTheory ProbabilityTheory Matrix
open Letters.Channel (Space)
open Capacity.NoiseComparison (densityMeasure gaussian_density)
open scoped ENNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- The output density evaluated by averaging the noise density over the
    input law. -/
def additiveDensity (P : Measure Ω) (F : Ω → Space n) (f : Space n → ℝ)
    (y : Space n) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (f (y - F x)) ∂P

/-- The signal contribution to the packing log likelihood. -/
def additiveScore (P : Measure Ω) (F : Ω → Space n) (f : Space n → ℝ)
    (x : Ω) (y : Space n) : ℝ :=
  Real.log (f (y - F x) / (additiveDensity P F f y).toReal)

theorem measurable_additiveDensity (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Ω → Space n} (hF : Measurable F) {f : Space n → ℝ} (hf : Measurable f) :
    Measurable (additiveDensity P F f) :=
  ((hf.comp (measurable_fst.sub (hF.comp measurable_snd))).ennreal_ofReal
    (α := Space n × Ω)).lintegral_prod_right'

theorem measurable_additiveScore (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Ω → Space n} (hF : Measurable F) {f : Space n → ℝ} (hf : Measurable f) :
    Measurable (fun p : Ω × Space n => additiveScore P F f p.1 p.2) :=
  ((hf.comp (measurable_snd.sub (hF.comp measurable_fst))).div
    ((measurable_additiveDensity P hF hf).ennreal_toReal.comp measurable_snd)).log

/-- The test score has exponential moment one under a fresh independent
    input, for each fixed signal observation. -/
theorem additiveScore_normalized (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Ω → Space n} (hF : Measurable F) {f : Space n → ℝ} (hf : Measurable f)
    (hfp : ∀ z, 0 < f z) {b : ℝ} (hfb : ∀ z, f z ≤ b) (y : Space n) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (additiveScore P F f x y)) ∂P) = 1 := by
  let d := additiveDensity P F f y
  have hm : Measurable (fun x => ENNReal.ofReal (f (y - F x))) :=
    (hf.comp (measurable_const.sub hF)).ennreal_ofReal
  have hp : 0 < d := by
    change 0 < ∫⁻ x, ENNReal.ofReal (f (y - F x)) ∂P
    rw [lintegral_pos_iff_support hm]
    have he : Function.support (fun x => ENNReal.ofReal (f (y - F x))) = Set.univ := by
      ext x
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (ENNReal.ofReal_pos.mpr (hfp _)).ne'
    rw [he, measure_univ]
    exact zero_lt_one
  have ht : d ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    calc
      d ≤ ∫⁻ _ : Ω, ENNReal.ofReal b ∂P :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hfb (y - F x))
      _ = ENNReal.ofReal b := by simp
  have hd : 0 < d.toReal := ENNReal.toReal_pos hp.ne' ht
  have he (x : Ω) : ENNReal.ofReal (Real.exp (additiveScore P F f x y)) =
      ENNReal.ofReal (f (y - F x)) * d⁻¹ := by
    change ENNReal.ofReal (Real.exp (Real.log (f (y - F x) / d.toReal))) = _
    rw [Real.exp_log (div_pos (hfp _) hd), ENNReal.ofReal_div_of_pos hd,
      ENNReal.ofReal_toReal ht, div_eq_mul_inv]
  simp_rw [he]
  rw [lintegral_mul_const _ hm]
  change d * d⁻¹ = 1
  rw [← div_eq_mul_inv, ENNReal.div_self hp.ne' ht]

/-- The convolution is a density of the actual additive output law. -/
theorem additiveDensity_law (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Ω → Space n} (hF : Measurable F) {f : Space n → ℝ} (hf : Measurable f) :
    ((P.prod (densityMeasure f)).map (fun p => F p.1 + p.2)) =
      volume.withDensity (additiveDensity P F f) := by
  let T : Ω × Space n → Ω × Space n := fun p => (p.1, F p.1 + p.2)
  let d : Ω × Space n → ℝ≥0∞ := fun p => ENNReal.ofReal (f (p.2 - F p.1))
  have hT : Measurable T := measurable_fst.prodMk ((hF.comp measurable_fst).add measurable_snd)
  have hd : Measurable d := (hf.comp (measurable_snd.sub (hF.comp measurable_fst))).ennreal_ofReal
  have he : ((P.prod (densityMeasure f)).map T).map Prod.snd =
      (P.prod (densityMeasure f)).map (fun p => F p.1 + p.2) := by
    rw [Measure.map_map measurable_snd hT]
    rfl
  rw [← he, show (P.prod (densityMeasure f)).map T = (P.prod volume).withDensity d
    from shifted_joint_density P hF hf]
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hφs : Measurable (fun p : Ω × Space n => φ p.2) := hφ.comp measurable_snd
  rw [lintegral_map hφ measurable_snd, lintegral_withDensity_eq_lintegral_mul _ hd hφs,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_additiveDensity P hF hf) hφ,
    lintegral_prod_symm' _ (hd.mul hφs)]
  apply lintegral_congr
  intro y
  have hm : Measurable (fun x => ENNReal.ofReal (f (y - F x))) :=
    (hf.comp (measurable_const.sub hF)).ennreal_ofReal
  exact lintegral_mul_const (φ y) hm

/-- Where the output is represented by a Gaussian density, the pointwise
    convolution used for packing agrees with that density almost everywhere. -/
theorem additiveDensity_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Ω → Space n} (hF : Measurable F) {f g : Space n → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hl : ((P.prod (densityMeasure f)).map (fun p => F p.1 + p.2)) = densityMeasure g) :
    additiveDensity P F f =ᵐ[(volume : Measure (Space n))] (fun y => ENNReal.ofReal (g y)) := by
  apply (withDensity_eq_iff_of_sigmaFinite (measurable_additiveDensity P hF hf).aemeasurable
    hg.ennreal_ofReal.aemeasurable).mp
  exact (additiveDensity_law P hF hf).symm.trans hl

/-- A positive definite centered Gaussian has a positive bounded density,
    together with its quadratic log-density identity. -/
theorem gaussian_bounded_density {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    ∃ (f : Space n → ℝ) (b : ℝ), Measurable f ∧ (∀ x, 0 < f x) ∧ (∀ x, f x ≤ b) ∧
      multivariateGaussian 0 D = densityMeasure f ∧
      ∀ x, -Real.log (f x) = ⟪D⁻¹.toEuclideanLin x, x⟫ / 2 +
        (n : ℝ) / 2 * Real.log (2 * Real.pi) + Real.log D.det / 2 := by
  obtain ⟨f, hf, hp, hl, hlog⟩ := gaussian_density hD
  let b := -((n : ℝ) / 2 * Real.log (2 * Real.pi) + Real.log D.det / 2)
  refine ⟨f, Real.exp b, hf, hp, ?_, hl, hlog⟩
  intro x
  apply (Real.log_le_log_iff (hp x) (Real.exp_pos _)).1
  rw [Real.log_exp]
  have hq : 0 ≤ ⟪D⁻¹.toEuclideanLin x, x⟫ := by
    rw [real_inner_comm, show D⁻¹.toEuclideanLin x = toEuclideanCLM (𝕜 := ℝ) D⁻¹ x from rfl,
      inner_toEuclideanCLM]
    simpa only [star_trivial] using hD.inv.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  dsimp only [b]
  linarith only [hlog x, hq]

end Networks.NoisyGaussian
