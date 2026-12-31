import Capacity.Gaussian
import Capacity.GaussianEnergy
import Letters.GaussianInputs
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Exact smoothed entropy for Gaussian words. The signal covariance can
be singular. The change of variables uses only the covariance after noise. -/
noncomputable section

namespace Capacity.Channel

open MeasureTheory ProbabilityTheory Matrix Letters.Channel Letters.Smoothed
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace ENNReal

variable {n : ℕ}

private theorem density_pullback (L : Space n →ₗ[ℝ] Space n) (hl : L.det ≠ 0)
    {f : Space n → ℝ} (hf : Measurable f) (hp : ∀ x, 0 < f x)
    (he : (stdGaussian (Space n)).map L = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∀ᵐ z ∂stdGaussian (Space n), f (L z) = Letters.GaussianList.pdf 1 z / |L.det| := by
  let g := fun x => ENNReal.ofReal (f x)
  let J := |L.det|
  have hj : 0 < J := abs_pos.mpr hl
  have hm := L.continuous_of_finiteDimensional.measurable
  have hg : Measurable g := hf.ennreal_ofReal
  have hL : MeasurableEmbedding L :=
    (L.equivOfDetNeZero hl).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hc : volume.withDensity (fun z => ENNReal.ofReal J * g (L z)) = stdGaussian (Space n) := by
    apply hL.map_injective
    have hu : (volume.withDensity (fun z => ENNReal.ofReal J * g (L z))).map L =
        (volume.map L).withDensity (ENNReal.ofReal J • g) := by
      ext s hs
      rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
        setLIntegral_map hs (hg.const_smul _) hm]
      rfl
    rw [hu, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hl, abs_inv,
      withDensity_smul_measure, withDensity_smul _ hg, smul_smul,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hj.ne',
      ENNReal.ofReal_one, one_smul, he]
  have ha : stdGaussian (Space n) ≪ volume := by
    rw [← Letters.GaussianList.gaussian_one]
    exact withDensity_absolutelyContinuous _ _
  apply ha.ae_le
  rw [← Letters.GaussianList.gaussian_one] at hc
  have hh := (withDensity_eq_iff_of_sigmaFinite (μ := volume)
    ((measurable_const (a := ENNReal.ofReal J)).mul (hg.comp hm)).aemeasurable
    (Letters.GaussianList.continuous_pdf (E := Space n) 1).measurable.ennreal_ofReal.aemeasurable).mp hc
  filter_upwards [hh] with z hz
  change ENNReal.ofReal J * ENNReal.ofReal (f (L z)) =
    ENNReal.ofReal (Letters.GaussianList.pdf 1 z) at hz
  apply (eq_div_iff hj.ne').mpr
  rw [mul_comm]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hj.le, ENNReal.toReal_ofReal (hp _).le,
    ENNReal.toReal_ofReal (Letters.GaussianList.pdf_pos one_pos _).le] using congrArg ENNReal.toReal hz

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Space n}

private theorem entropy_of_linear_noise (hX : Measurable X) (L : Space n →ₗ[ℝ] Space n)
    (hl : L.det ≠ 0)
    (he : (μ.prod (stdGaussian (Space n))).map (fun p => X p.1 + p.2) =
      (stdGaussian (Space n)).map L) :
    entropy μ X = (n : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) + Real.log |L.det| := by
  have hm : Measurable (fun y => -Real.log (density μ X y)) := (measurable_density hX).log.neg
  have ho : Measurable (fun p : Ω × Space n => X p.1 + p.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have hp := density_pullback L hl (measurable_density (μ := μ) hX) (density_pos hX)
    (he.symm.trans (observation_law hX))
  rw [entropy_eq hX, ← integral_map ho.aemeasurable hm.aestronglyMeasurable, he,
    integral_map L.continuous_of_finiteDimensional.measurable.aemeasurable hm.aestronglyMeasurable]
  have hi : Integrable (fun z : Space n => ‖z‖ ^ 2) (stdGaussian (Space n)) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  let c := (n : ℝ) / 2 * Real.log (2 * Real.pi) + Real.log |L.det|
  trans ∫ z : Space n, ‖z‖ ^ 2 / 2 + c ∂stdGaussian (Space n)
  · apply integral_congr_ae
    filter_upwards [hp] with z hz
    rw [hz, Real.log_div (Letters.GaussianList.pdf_pos one_pos _).ne' (abs_ne_zero.mpr hl),
      Letters.GaussianList.pdf, Real.log_div (Real.exp_pos _).ne'
        (show Letters.GaussianList.mass (Space n) 1 ≠ 0 by unfold Letters.GaussianList.mass; positivity),
      Real.log_exp, Letters.GaussianList.mass, Real.log_rpow (by positivity)]
    simp only [Space, finrank_euclideanSpace, Fintype.card_fin, mul_one, c]
    ring
  · rw [integral_add (hi.div_const 2) (integrable_const _), integral_div, Letters.MarkFisher.second,
      integral_const, probReal_univ, one_smul]
    simp only [Space, finrank_euclideanSpace, Fintype.card_fin, c]
    ring

private def centered (μ : Measure Ω) (X : Ω → Space n) (S : Matrix (Fin n) (Fin n) ℝ) :=
  ∀ t : Space n, charFun (μ.map X) t = Complex.exp (-(⟪S.toEuclideanLin t, t⟫ : ℂ) / 2)

private theorem centered_linear (A : Matrix (Fin n) (Fin n) ℝ) :
    centered (stdGaussian (Space n)) A.toEuclideanLin (A * Aᵀ) := by
  intro t
  have hm := A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hs : charFun ((stdGaussian (Space n)).map A.toEuclideanLin) t =
      charFun (stdGaussian (Space n)) (A.toEuclideanLin.adjoint t) := by
    rw [charFun_apply, charFun_apply,
      integral_map hm.aemeasurable (by fun_prop)]
    simp only [LinearMap.adjoint_inner_right]
  have hA : (A * Aᵀ).toEuclideanLin =
      A.toEuclideanLin.comp A.toEuclideanLin.adjoint := by
    rw [← A.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
    exact toLpLin_mul 2 2 2 A Aᵀ
  rw [hs, charFun_stdGaussian, hA, LinearMap.comp_apply, ← LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, Complex.ofReal_pow]

private theorem centered_add {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {Y : Ω' → Space n} {S T : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hx : centered μ X S) (hy : centered ν Y T) :
    centered (μ.prod ν) (fun p => X p.1 + Y p.2) (S + T) := by
  have hi : IndepFun (fun p : Ω × Ω' => X p.1) (fun p => Y p.2) (μ.prod ν) :=
    indepFun_prod hX hY
  have h₁ : Measurable (fun p : Ω × Ω' => X p.1) := hX.comp measurable_fst
  have h₂ : Measurable (fun p : Ω × Ω' => Y p.2) := hY.comp measurable_snd
  intro t
  rw [hi.charFun_map_fun_add_eq_mul h₁.aemeasurable h₂.aemeasurable, Pi.mul_apply]
  change charFun ((μ.prod ν).map (X ∘ Prod.fst)) t *
    charFun ((μ.prod ν).map (Y ∘ Prod.snd)) t = _
  rw [← Measure.map_map hX measurable_fst, ← Measure.map_map hY measurable_snd,
    measurePreserving_fst.map_eq, measurePreserving_snd.map_eq, hx t, hy t,
    ← Complex.exp_add, map_add, LinearMap.add_apply, inner_add_left, Complex.ofReal_add]
  congr 1
  ring

private theorem entropy_centered {S : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hx : centered μ X S) (hS : S.PosSemidef) :
    entropy μ X = (n : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) +
      Real.log (1 + S).det / 2 := by
  let A := CFC.sqrt (1 + S)
  let L := A.toEuclideanLin
  have ha : A * Aᵀ = 1 + S := sqrt_mul_transpose_sqrt (PosSemidef.one.add hS)
  have he : L.det ^ 2 = (1 + S).det := by
    have hu : L.det = A.det := by
      unfold L
      rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    rw [hu, sq, ← ha, det_mul, det_transpose]
  have hl : L.det ≠ 0 := by
    have hh := det_noise_ge_one hS
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at he
    linarith
  have hn : centered (stdGaussian (Space n)) id (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro t
    rw [Measure.map_id, charFun_stdGaussian]
    have hi : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin = LinearMap.id := toLpLin_one 2
    rw [hi, LinearMap.id_apply, real_inner_self_eq_norm_sq, Complex.ofReal_pow]
  have ho : (μ.prod (stdGaussian (Space n))).map (fun p => X p.1 + p.2) =
      (stdGaussian (Space n)).map L := by
    apply Measure.ext_of_charFun
    funext t
    have hy := centered_add hX measurable_id hx hn t
    have hz := centered_linear A t
    rw [ha, add_comm] at hz
    exact hy.trans hz.symm
  rw [entropy_of_linear_noise hX L hl ho, ← he, Real.log_pow, Real.log_abs]
  ring

private theorem centered_transformed (A : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    centered (stdGaussian (Space n)) (fun x => A.toEuclideanLin (gaussianInput S x))
      (A * S * Aᵀ) := by
  have h := centered_linear (A * CFC.sqrt S)
  have he : (A * CFC.sqrt S) * (A * CFC.sqrt S)ᵀ = A * S * Aᵀ := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A (CFC.sqrt S),
      sqrt_mul_transpose_sqrt hS]
  rw [he, show (A * CFC.sqrt S).toEuclideanLin =
    A.toEuclideanLin.comp (CFC.sqrt S).toEuclideanLin from toLpLin_mul 2 2 2 _ _] at h
  exact h

theorem entropy_gaussianInput (A : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    entropy (stdGaussian (Space n)) (fun x => A.toEuclideanLin (gaussianInput S x)) =
      (n : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) + Real.log (1 + A * S * Aᵀ).det / 2 := by
  apply entropy_centered _ (centered_transformed A hS)
  · simpa using hS.mul_mul_conjTranspose_same A
  · exact A.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (measurable_gaussianInput S)

private theorem entropy_pair_of_centered {Y : Ω → Space n} {S T : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hx : centered μ X S) (hy : centered μ Y T)
    (hs : S.PosSemidef) (ht : T.PosSemidef) :
    entropy (μ.prod μ) (fun p => X p.1 + Y p.2) =
      (n : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) + Real.log (1 + S + T).det / 2 := by
  have hm : Measurable (fun p : Ω × Ω => X p.1 + Y p.2) :=
    (hX.comp measurable_fst).add (hY.comp measurable_snd)
  rw [add_assoc (1 : Matrix (Fin n) (Fin n) ℝ)]
  exact entropy_centered hm (centered_add hX hY hx hy) (hs.add ht)

/-- The channel applied to a Gaussian word. -/
def propagatedGaussian (A S : Matrix (Fin n) (Fin n) ℝ) (x : Space n) : Space n :=
  A.toEuclideanLin (gaussianInput S x)

private theorem measurable_propagatedGaussian (A S : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (propagatedGaussian A S) :=
  A.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp (measurable_gaussianInput S)

private theorem center_propagatedGaussian (A : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    centered (stdGaussian (Space n)) (propagatedGaussian A S) (A * S * Aᵀ) :=
  centered_transformed A hS

private theorem psd_propagated (A : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) : (A * S * Aᵀ).PosSemidef := by
  simpa using hS.mul_mul_conjTranspose_same A

theorem entropy_gaussianInput_pair (A B : Matrix (Fin n) (Fin n) ℝ)
    {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    entropy ((stdGaussian (Space n)).prod (stdGaussian (Space n)))
      (fun p => propagatedGaussian A S p.1 + propagatedGaussian B T p.2) =
      (n : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) +
        Real.log (1 + A * S * Aᵀ + B * T * Bᵀ).det / 2 :=
  entropy_pair_of_centered (n := n) (Ω := Space n) (μ := stdGaussian (Space n))
    (X := propagatedGaussian A S) (Y := propagatedGaussian B T)
    (S := A * S * Aᵀ) (T := B * T * Bᵀ)
    (measurable_propagatedGaussian A S) (measurable_propagatedGaussian B T)
    (center_propagatedGaussian A hS) (center_propagatedGaussian B hT)
    (psd_propagated A hS) (psd_propagated B hT)

end Capacity.Channel
