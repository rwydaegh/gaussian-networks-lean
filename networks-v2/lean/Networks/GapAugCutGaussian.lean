import Networks.GapAugCutDet
import Capacity.GaussianEntropy
import Letters.OutputDivergence
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Independent Gaussian coordinates, with repeated labels for inputs which
send the same symbol. Revealing one input reveals its entire label class. -/

noncomputable section

namespace Networks.GapAugCut

open Matrix MeasureTheory ProbabilityTheory Letters.Channel Letters.Smoothed
open scoped Classical ENNReal RealInnerProductSpace MatrixOrder

variable {l : Type} [Fintype l]

/-- Independent standard real Gaussians indexed by the labels of the senders. -/
def latentLaw (l : Type) [Fintype l] : Measure (l → ℝ) :=
  Measure.pi (fun _ : l => gaussianReal 0 1)

instance latentLaw_probability : IsProbabilityMeasure (latentLaw l) := by
  unfold latentLaw
  infer_instance

theorem latent_moment (a : l) : MemLp (fun z : l → ℝ => z a) 2 (latentLaw l) := by
  exact IsGaussian.memLp_two_id.comp_measurePreserving
    (measurePreserving_eval (fun _ : l => gaussianReal 0 1) a)

set_option maxHeartbeats 1000000 in
/-- A rectangular linear transformation of independent Gaussian coordinates,
with the unit Gaussian observation noise included in `entropy`. -/
theorem entropy_latent {n : ℕ} (M : Matrix (Fin n) l ℝ) :
    entropy (latentLaw l) (fun z => M.toEuclideanLin (WithLp.toLp 2 z)) -
      Letters.OutputDivergence.noise n = Real.log (1 + M * Mᵀ).det / 2 := by
  let S := M * Mᵀ
  let R := CFC.sqrt S
  have hS : S.PosSemidef := by simpa [S] using posSemidef_self_mul_conjTranspose M
  have hR : R * Rᵀ = S := Capacity.Channel.sqrt_mul_transpose_sqrt hS
  have hlaw (k : Type) [Fintype k] (A : Matrix (Fin n) k ℝ) (t : Space n) :
      charFun ((stdGaussian (EuclideanSpace ℝ k)).map A.toEuclideanLin) t =
        Complex.exp (-(⟪(A * Aᵀ).toEuclideanLin t, t⟫ : ℂ) / 2) := by
    have hm := A.toEuclideanLin.continuous_of_finiteDimensional.measurable
    have hs : charFun ((stdGaussian (EuclideanSpace ℝ k)).map A.toEuclideanLin) t =
        charFun (stdGaussian (EuclideanSpace ℝ k)) (A.toEuclideanLin.adjoint t) := by
      rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
      simp only [LinearMap.adjoint_inner_right]
    have he : (A * Aᵀ).toEuclideanLin = A.toEuclideanLin.comp A.toEuclideanLin.adjoint := by
      rw [← A.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
      exact toLpLin_mul 2 2 2 A Aᵀ
    rw [hs, charFun_stdGaussian, he, LinearMap.comp_apply, ← LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, Complex.ofReal_pow]
  have he : (latentLaw l).map (fun z => M.toEuclideanLin (WithLp.toLp 2 z)) =
      (stdGaussian (Space n)).map R.toEuclideanLin := by
    change (latentLaw l).map (M.toEuclideanLin ∘ (MeasurableEquiv.toLp 2 (l → ℝ))) = _
    rw [← Measure.map_map M.toEuclideanLin.continuous_of_finiteDimensional.measurable
      (MeasurableEquiv.toLp 2 _).measurable,
      show (latentLaw l).map (MeasurableEquiv.toLp 2 (l → ℝ)) = stdGaussian (EuclideanSpace ℝ l) from
        map_pi_eq_stdGaussian]
    apply Measure.ext_of_charFun
    funext t
    change charFun ((stdGaussian (EuclideanSpace ℝ l)).map M.toEuclideanLin) t =
      charFun ((stdGaussian (EuclideanSpace ℝ (Fin n))).map R.toEuclideanLin) t
    have hright := hlaw (Fin n) R t
    rw [hR] at hright
    exact (hlaw l M t).trans hright.symm
  have hM : Measurable (fun z => M.toEuclideanLin (WithLp.toLp 2 z)) :=
    M.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (MeasurableEquiv.toLp 2 _).measurable
  have hRm : Measurable R.toEuclideanLin := R.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have h₁ := Capacity.Channel.entropy_gaussianInput (1 : Matrix (Fin n) (Fin n) ℝ) hS
  rw [toLpLin_one 2] at h₁
  simp only [LinearMap.id_apply, transpose_one, mul_one, one_mul] at h₁
  have hd : density (latentLaw l) (fun z => M.toEuclideanLin (WithLp.toLp 2 z)) =
      density (stdGaussian (Space n)) R.toEuclideanLin := by
    rw [← Letters.GaussianChannel.density_map _ hM, he, Letters.GaussianChannel.density_map _ hRm]
  have hx : entropy (latentLaw l) (fun z => M.toEuclideanLin (WithLp.toLp 2 z)) =
      entropy (stdGaussian (Space n)) (Capacity.Channel.gaussianInput S) := by
    unfold entropy
    rw [hd]
    rfl
  rw [hx, h₁, Letters.OutputDivergence.noise_eq]
  simp only [S]
  ring

end Networks.GapAugCut
