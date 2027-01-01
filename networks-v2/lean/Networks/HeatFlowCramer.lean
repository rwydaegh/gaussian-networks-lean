import Networks.HeatFlowData
import Networks.LupinMatrix
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Weighted score matrices and the matrix Cramér--Rao inequality. -/

noncomputable section

namespace Networks.HeatFlow

open MeasureTheory Matrix
open scoped BigOperators

section Weighted

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
variable (μ : Measure α) (f : α → ℝ) (u v z : α → ι → ℝ)

/-- Entrywise integrability of a weighted second moment. -/
def CrossIntegrable : Prop :=
  ∀ i j, Integrable (fun y => f y * u y i * v y j) μ

/-- The weighted cross moment, with no normalization or centering implicit. -/
def crossMoment : Matrix ι ι ℝ :=
  fun i j => ∫ y, f y * u y i * v y j ∂μ

variable {μ f u v z} in
omit [Fintype ι] [DecidableEq ι] in
theorem CrossIntegrable.swap (h : CrossIntegrable μ f u v) :
    CrossIntegrable μ f v u := by
  intro i j
  convert h j i using 1; ext y; ring

omit [Fintype ι] [DecidableEq ι] in
theorem crossMoment_swap : crossMoment μ f v u = (crossMoment μ f u v)ᵀ := by
  ext i j
  apply integral_congr_ae
  filter_upwards [] with y
  ring

variable {μ f u v z} in
omit [Fintype ι] [DecidableEq ι] in
theorem CrossIntegrable.sub_left (h₁ : CrossIntegrable μ f u z)
    (h₂ : CrossIntegrable μ f v z) :
    CrossIntegrable μ f (fun y => u y - v y) z := by
  intro i j
  convert (h₁ i j).sub (h₂ i j) using 1; ext y; simp only [Pi.sub_apply]; ring

variable {μ f u v z} in
omit [Fintype ι] [DecidableEq ι] in
theorem CrossIntegrable.sub_right (h₁ : CrossIntegrable μ f z u)
    (h₂ : CrossIntegrable μ f z v) :
    CrossIntegrable μ f z (fun y => u y - v y) := by
  exact (h₁.swap.sub_left h₂.swap).swap

omit [Fintype ι] [DecidableEq ι] in
theorem crossMoment_sub_left (h₁ : CrossIntegrable μ f u z)
    (h₂ : CrossIntegrable μ f v z) :
    crossMoment μ f (fun y => u y - v y) z =
      crossMoment μ f u z - crossMoment μ f v z := by
  ext i j
  change (∫ y, f y * (u y i - v y i) * z y j ∂μ) = _
  simp_rw [mul_sub, sub_mul]
  exact integral_sub (h₁ i j) (h₂ i j)

omit [Fintype ι] [DecidableEq ι] in
theorem crossMoment_sub_right (h₁ : CrossIntegrable μ f z u)
    (h₂ : CrossIntegrable μ f z v) :
    crossMoment μ f z (fun y => u y - v y) =
      crossMoment μ f z u - crossMoment μ f z v := by
  rw [crossMoment_swap, crossMoment_sub_left μ f u v z h₁.swap h₂.swap,
    transpose_sub, ← crossMoment_swap, ← crossMoment_swap]

variable {μ f u v z} in
omit [DecidableEq ι] in
theorem CrossIntegrable.mulVec_left (h : CrossIntegrable μ f u v)
    (P : Matrix ι ι ℝ) :
    CrossIntegrable μ f (fun y => P *ᵥ u y) v := by
  intro i j
  have hs : Integrable (fun y => ∑ k, P i k * (f y * u y k * v y j)) μ :=
    integrable_finsetSum _ (fun k _ => (h k j).const_mul (P i k))
  convert hs using 1
  ext y
  simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {μ f u v z} in
omit [DecidableEq ι] in
theorem CrossIntegrable.mulVec_right (h : CrossIntegrable μ f u v)
    (P : Matrix ι ι ℝ) :
    CrossIntegrable μ f u (fun y => P *ᵥ v y) :=
  (h.swap.mulVec_left P).swap

omit [DecidableEq ι] in
theorem crossMoment_mulVec_left (h : CrossIntegrable μ f u v)
    (P : Matrix ι ι ℝ) :
    crossMoment μ f (fun y => P *ᵥ u y) v = P * crossMoment μ f u v := by
  ext i j
  change (∫ y, f y * (∑ k, P i k * u y k) * v y j ∂μ) = _
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun k _ => by
    convert (h k j).const_mul (P i k) using 1; ext y; ring)]
  simp only [Matrix.mul_apply, crossMoment]
  apply Finset.sum_congr rfl
  intro k _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  ring

omit [DecidableEq ι] in
theorem crossMoment_mulVec_right (h : CrossIntegrable μ f u v)
    (P : Matrix ι ι ℝ) :
    crossMoment μ f u (fun y => P *ᵥ v y) = crossMoment μ f u v * Pᵀ := by
  rw [crossMoment_swap, crossMoment_mulVec_left μ f v u h.swap,
    transpose_mul, ← crossMoment_swap]

omit [DecidableEq ι] in
/-- The Gram matrix of a nonnegative weighted vector field is positive. -/
theorem crossMoment_self_posSemidef (hf : ∀ᵐ y ∂μ, 0 ≤ f y)
    (h : CrossIntegrable μ f u u) : (crossMoment μ f u u).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial, crossMoment]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  · intro x
    rw [star_trivial]
    have he : x ⬝ᵥ (crossMoment μ f u u *ᵥ x) =
        ∫ y, f y * (∑ i, x i * u y i) ^ 2 ∂μ := by
      calc
        _ = ∑ i, ∑ j, ∫ y, (x i * x j) * (f y * u y i * u y j) ∂μ := by
          simp only [dotProduct, mulVec, crossMoment, Finset.mul_sum, integral_const_mul]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = ∫ y, ∑ i, ∑ j, (x i * x j) * (f y * u y i * u y j) ∂μ := by
          rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
            (fun j _ => (h i j).const_mul (x i * x j)))]
          apply Finset.sum_congr rfl
          intro i _
          exact (integral_finsetSum _ (fun j _ =>
            (h i j).const_mul (x i * x j))).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with y
          simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    rw [he]
    apply integral_nonneg_of_ae
    filter_upwards [hf] with y hy
    exact mul_nonneg hy (sq_nonneg _)

omit [DecidableEq ι] in
/-- Expansion of a residual score, before using integration by parts. -/
theorem crossMoment_residual (hgg : CrossIntegrable μ f u u)
    (hgz : CrossIntegrable μ f u z) (hzz : CrossIntegrable μ f z z)
    (P : Matrix ι ι ℝ) :
    crossMoment μ f (fun y => u y - P *ᵥ z y) (fun y => u y - P *ᵥ z y) =
      crossMoment μ f u u - crossMoment μ f u z * Pᵀ -
      P * (crossMoment μ f u z)ᵀ + P * crossMoment μ f z z * Pᵀ := by
  have hpg := hgz.swap.mulVec_left P
  have hgp := hgz.mulVec_right P
  have hpp := (hzz.mulVec_left P).mulVec_right P
  rw [crossMoment_sub_left μ f u (fun y => P *ᵥ z y)
    (fun y => u y - P *ᵥ z y) (hgg.sub_right hgp) (hpg.sub_right hpp)]
  rw [crossMoment_sub_right μ f u (fun y => P *ᵥ z y) u hgg hgp,
    crossMoment_sub_right μ f u (fun y => P *ᵥ z y) (fun y => P *ᵥ z y) hpg hpp]
  rw [crossMoment_mulVec_right μ f u z hgz,
    crossMoment_mulVec_left μ f z u hgz.swap,
    crossMoment_swap μ f u z,
    crossMoment_mulVec_right μ f (fun y => P *ᵥ z y) z (hzz.mulVec_left P),
    crossMoment_mulVec_left μ f z z hzz]
  abel

/-- The score identity used in the replacement argument. The moment condition
is exactly the coordinate integration-by-parts identity. -/
theorem score_residual_identity (hgg : CrossIntegrable μ f u u)
    (hgz : CrossIntegrable μ f u z) (hzz : CrossIntegrable μ f z z)
    (hscore : crossMoment μ f u z = 1) (P : Matrix ι ι ℝ)
    (hP : P.IsHermitian) :
    crossMoment μ f (fun y => u y - P *ᵥ z y) (fun y => u y - P *ᵥ z y) =
      crossMoment μ f u u - 2 • P + P * crossMoment μ f z z * P := by
  have hPt : Pᵀ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.eq
  rw [crossMoment_residual μ f u z hgg hgz hzz P, hscore, transpose_one,
    one_mul, mul_one, hPt]
  module

theorem score_residual_posSemidef (hf : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hgg : CrossIntegrable μ f u u) (hgz : CrossIntegrable μ f u z)
    (hzz : CrossIntegrable μ f z z) (hscore : crossMoment μ f u z = 1)
    (P : Matrix ι ι ℝ) (hP : P.IsHermitian) :
    (crossMoment μ f u u - 2 • P + P * crossMoment μ f z z * P).PosSemidef := by
  rw [← score_residual_identity μ f u z hgg hgz hzz hscore P hP]
  exact crossMoment_self_posSemidef μ f _ hf
    ((hgg.sub_left (hgz.swap.mulVec_left P)).sub_right
      ((hgz.mulVec_right P).sub_left ((hzz.mulVec_left P).mulVec_right P)))

omit [DecidableEq ι] in
theorem crossMoment_self_trace (h : CrossIntegrable μ f u u) :
    (crossMoment μ f u u).trace = ∫ y, f y * ∑ i, (u y i) ^ 2 ∂μ := by
  change (∑ i, ∫ y, f y * u y i * u y i ∂μ) = _
  rw [← integral_finsetSum _ (fun i _ => h i i)]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [Finset.mul_sum, pow_two, mul_assoc]

theorem score_matched_identity
    (hgg : CrossIntegrable μ f u u) (hgz : CrossIntegrable μ f u z)
    (hzz : CrossIntegrable μ f z z) (hscore : crossMoment μ f u z = 1)
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (hcov : crossMoment μ f z z = K) :
    crossMoment μ f (fun y => u y - K⁻¹ *ᵥ z y) (fun y => u y - K⁻¹ *ᵥ z y) =
      crossMoment μ f u u - K⁻¹ := by
  rw [score_residual_identity μ f u z hgg hgz hzz hscore K⁻¹ hK.isHermitian.inv,
    hcov, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hK.det_pos.ne'), one_mul]
  module

theorem score_matched_posSemidef (hf : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hgg : CrossIntegrable μ f u u) (hgz : CrossIntegrable μ f u z)
    (hzz : CrossIntegrable μ f z z) (hscore : crossMoment μ f u z = 1)
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (hcov : crossMoment μ f z z = K) :
    (crossMoment μ f u u - K⁻¹).PosSemidef := by
  have h := score_residual_posSemidef μ f u z hf hgg hgz hzz hscore K⁻¹ hK.isHermitian.inv
  rw [hcov, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hK.det_pos.ne'), one_mul] at h
  convert h using 1
  module

end Weighted

section MatrixConsequences

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inverse covariance order, proved by completing a matrix square. -/
theorem inverse_order {B K : Matrix ι ι ℝ} (hB : B.PosDef) (hK : K.PosDef)
    (hBK : (K - B).PosSemidef) : (B⁻¹ - K⁻¹).PosSemidef := by
  let D := B⁻¹ - K⁻¹
  have hD : D.IsHermitian := hB.isHermitian.inv.sub hK.isHermitian.inv
  have h₁ := hB.posSemidef.conjTranspose_mul_mul_same D
  have h₂ := hBK.conjTranspose_mul_mul_same K⁻¹
  rw [hD.eq] at h₁
  rw [hK.isHermitian.inv.eq] at h₂
  have hBB := nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hBB' := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hKK := nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK.det_pos.ne')
  have he : D * B * D + K⁻¹ * (K - B) * K⁻¹ = B⁻¹ - K⁻¹ := by
    calc
      _ = B⁻¹ * B * B⁻¹ - B⁻¹ * B * K⁻¹ - K⁻¹ * (B * B⁻¹) +
          K⁻¹ * K * K⁻¹ := by dsimp only [D]; noncomm_ring
      _ = _ := by rw [hBB, hBB', hKK]; simp
  rw [← he]
  exact h₁.add h₂

set_option maxHeartbeats 1000000 in
open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem inverse_square_bound_of_half_le {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (hlower : (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef) :
    ((4 : ℝ) • (1 : Matrix ι ι ℝ) - B⁻¹ * B⁻¹).PosSemidef := by
  have hhalf : ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hhalfInv : ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))⁻¹ = (2 : ℝ) • 1 := by
    apply Matrix.inv_eq_left_inv
    simp [smul_smul]
  have hupper := inverse_order hhalf hB hlower
  rw [hhalfInv] at hupper
  have hplus : ((2 : ℝ) • (1 : Matrix ι ι ℝ) + B⁻¹).PosSemidef :=
    (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)).add hB.inv.posSemidef
  have htwo : (2 : ℝ) • (1 : Matrix ι ι ℝ) = 1 + 1 := by module
  have hfour : (4 : ℝ) • (1 : Matrix ι ι ℝ) = 1 + 1 + 1 + 1 := by module
  have hc : Commute ((2 : ℝ) • (1 : Matrix ι ι ℝ) - B⁻¹)
      ((2 : ℝ) • (1 : Matrix ι ι ℝ) + B⁻¹) := by
    change _ * _ = _ * _
    rw [htwo]
    noncomm_ring
  have hprod := Commute.mul_nonneg hupper.nonneg hplus.nonneg hc
  have hprod' := Matrix.nonneg_iff_posSemidef.mp hprod
  convert hprod' using 1
  rw [htwo, hfour]
  noncomm_ring

theorem trace_sandwich_le {D P : Matrix ι ι ℝ} {a : ℝ}
    (hD : D.PosSemidef) (hP : (a • (1 : Matrix ι ι ℝ) - P * P).PosSemidef) :
    (P * D * P).trace ≤ a * D.trace := by
  have h := Lupin.trace_product_nonneg hD hP
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h
  have he : (D * (P * P)).trace = (P * D * P).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  rw [he] at h
  linarith

/-- A negative covariance slope converts relative Fisher information into an
entropy-deficit loss. No commutation of the two matrices is required. -/
theorem segment_trace_bound {Q S : Matrix ι ι ℝ} {c : ℝ}
    (hQ : Q.PosSemidef) (hS : ((-c) • (1 : Matrix ι ι ℝ) - S).PosSemidef) :
    (Q * S).trace ≤ -c * Q.trace := by
  have h := Lupin.trace_product_nonneg hQ hS
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h
  linarith

omit [DecidableEq ι] in
/-- The score identity with an approximate covariance gives the lower bound
used while adding noise to the original observation. -/
theorem score_trace_lower {J P K D : Matrix ι ι ℝ}
    (hscore : (J - 2 • P + P * (K + D) * P).PosSemidef)
    (hPKP : P * K * P = P) :
    P.trace - (P * D * P).trace ≤ J.trace := by
  have he : J - 2 • P + P * (K + D) * P = J - P + P * D * P := by
    rw [Matrix.mul_add, Matrix.add_mul, hPKP]
    module
  rw [he] at hscore
  have h := hscore.trace_nonneg
  simp only [Matrix.trace_add, Matrix.trace_sub] at h
  linarith

/-- Algebra for a Gaussian reference with capped covariance. -/
theorem capped_reference_trace_identity (J P K B : Matrix ι ι ℝ)
    (hPBP : P * B * P = P) :
    (J - 2 • P + P * K * P).trace =
      (J - K⁻¹).trace + (P * (K - B) * P).trace - (P - K⁻¹).trace := by
  rw [Matrix.mul_sub, Matrix.sub_mul, hPBP]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul]
  ring

theorem capped_reference_trace_le {J P K B : Matrix ι ι ℝ} {w : ℝ}
    (hPBP : P * B * P = P) (horder : (P - K⁻¹).PosSemidef)
    (htail : (P * (K - B) * P).trace ≤ 4 * w) :
    (J - 2 • P + P * K * P).trace ≤ (J - K⁻¹).trace + 4 * w := by
  rw [capped_reference_trace_identity J P K B hPBP]
  linarith [horder.trace_nonneg]

theorem capped_reference_trace_le_of_covariance_order {J K B : Matrix ι ι ℝ} {w : ℝ}
    (hB : B.PosDef) (hK : K.PosDef) (hBK : (K - B).PosSemidef)
    (hcap : ((4 : ℝ) • (1 : Matrix ι ι ℝ) - B⁻¹ * B⁻¹).PosSemidef)
    (htail : (K - B).trace ≤ w) :
    (J - 2 • B⁻¹ + B⁻¹ * K * B⁻¹).trace ≤ (J - K⁻¹).trace + 4 * w := by
  apply capped_reference_trace_le
  · rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), one_mul]
  · exact inverse_order hB hK hBK
  · exact (trace_sandwich_le hBK hcap).trans (by linarith)

/-- The cap needed in the Gaussian-reference score bound follows from the
noise floor, independently of the size of the uncapped covariance. -/
theorem capped_reference_trace_le_of_half_le {J K B : Matrix ι ι ℝ} {w : ℝ}
    (hB : B.PosDef) (hK : K.PosDef) (hBK : (K - B).PosSemidef)
    (hlower : (B - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef)
    (htail : (K - B).trace ≤ w) :
    (J - 2 • B⁻¹ + B⁻¹ * K * B⁻¹).trace ≤ (J - K⁻¹).trace + 4 * w :=
  capped_reference_trace_le_of_covariance_order hB hK hBK
    (inverse_square_bound_of_half_le hB hlower) htail

end MatrixConsequences

section Mixture

open Letters.Channel

variable {Ω : Type*} [Fintype Ω] {n : ℕ}
variable (p : Ω → ℝ) (X : Ω → Space n) (H : CovMatrix n)

/-- The coordinate map used in the score moments. -/
def coordinates (y : Space n) : Fin n → ℝ := fun i => y i

theorem fisher_eq_crossMoment : fisher p X H =
    crossMoment volume (Heat.mixtureDensity p X H) (score p X H) (score p X H) := rfl

/-- The concrete matrix score identity. The analytic input consists only of
the indicated integrable moments and the integration-by-parts moment. -/
theorem fisher_residual_identity
    (hgg : CrossIntegrable volume (Heat.mixtureDensity p X H) (score p X H) (score p X H))
    (hgy : CrossIntegrable volume (Heat.mixtureDensity p X H) (score p X H) coordinates)
    (hyy : CrossIntegrable volume (Heat.mixtureDensity p X H) coordinates coordinates)
    (hibp : ∀ i j, (∫ y, Heat.mixtureDensity p X H y * score p X H y i * y j) =
      (1 : CovMatrix n) i j)
    {K P : CovMatrix n}
    (hcov : ∀ i j, (∫ y, Heat.mixtureDensity p X H y * y i * y j) = K i j)
    (hP : P.IsHermitian) :
    crossMoment volume (Heat.mixtureDensity p X H)
      (fun y => score p X H y - P *ᵥ coordinates y)
      (fun y => score p X H y - P *ᵥ coordinates y) =
      fisher p X H - 2 • P + P * K * P := by
  have h₁ : crossMoment volume (Heat.mixtureDensity p X H) (score p X H) coordinates = 1 :=
    Matrix.ext hibp
  have h₂ : crossMoment volume (Heat.mixtureDensity p X H) coordinates coordinates = K :=
    Matrix.ext hcov
  simpa only [h₂, ← fisher_eq_crossMoment] using
    score_residual_identity volume (Heat.mixtureDensity p X H) (score p X H) coordinates
      hgg hgy hyy h₁ P hP

theorem fisher_residual_posSemidef
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hgg : CrossIntegrable volume (Heat.mixtureDensity p X H) (score p X H) (score p X H))
    (hgy : CrossIntegrable volume (Heat.mixtureDensity p X H) (score p X H) coordinates)
    (hyy : CrossIntegrable volume (Heat.mixtureDensity p X H) coordinates coordinates)
    (hibp : ∀ i j, (∫ y, Heat.mixtureDensity p X H y * score p X H y i * y j) =
      (1 : CovMatrix n) i j)
    {K P : CovMatrix n}
    (hcov : ∀ i j, (∫ y, Heat.mixtureDensity p X H y * y i * y j) = K i j)
    (hP : P.IsHermitian) :
    (fisher p X H - 2 • P + P * K * P).PosSemidef := by
  rw [← fisher_residual_identity p X H hgg hgy hyy hibp hcov hP]
  exact crossMoment_self_posSemidef volume (Heat.mixtureDensity p X H) _
    (Filter.Eventually.of_forall fun y => (Heat.mixtureDensity_pos X hH hp hp1 y).le)
    ((hgg.sub_left (hgy.swap.mulVec_left P)).sub_right
      ((hgy.mulVec_right P).sub_left ((hyy.mulVec_left P).mulVec_right P)))

theorem fisher_cramerRao
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hgg : CrossIntegrable volume (Heat.mixtureDensity p X H) (score p X H) (score p X H))
    (hgy : CrossIntegrable volume (Heat.mixtureDensity p X H) (score p X H) coordinates)
    (hyy : CrossIntegrable volume (Heat.mixtureDensity p X H) coordinates coordinates)
    (hibp : ∀ i j, (∫ y, Heat.mixtureDensity p X H y * score p X H y i * y j) =
      (1 : CovMatrix n) i j)
    {K : CovMatrix n} (hK : K.PosDef)
    (hcov : ∀ i j, (∫ y, Heat.mixtureDensity p X H y * y i * y j) = K i j) :
    (fisher p X H - K⁻¹).PosSemidef := by
  have h₁ : crossMoment volume (Heat.mixtureDensity p X H) (score p X H) coordinates = 1 :=
    Matrix.ext hibp
  have h₂ : crossMoment volume (Heat.mixtureDensity p X H) coordinates coordinates = K :=
    Matrix.ext hcov
  exact score_matched_posSemidef volume (Heat.mixtureDensity p X H) (score p X H) coordinates
    (Filter.Eventually.of_forall fun y => (Heat.mixtureDensity_pos X hH hp hp1 y).le)
    hgg hgy hyy h₁ hK h₂

theorem relativeFisher_nonneg
    {K : CovMatrix n} (hcr : (fisher p X H - K⁻¹).PosSemidef) :
    0 ≤ relativeFisher p X H K := hcr.trace_nonneg

/-- The squared matching relative score is exactly the trace excess Fisher
information, rather than only an upper bound for it. -/
theorem matched_score_energy
    (hgg : CrossIntegrable volume (Heat.mixtureDensity p X H) (score p X H) (score p X H))
    (hgy : CrossIntegrable volume (Heat.mixtureDensity p X H) (score p X H) coordinates)
    (hyy : CrossIntegrable volume (Heat.mixtureDensity p X H) coordinates coordinates)
    (hibp : ∀ i j, (∫ y, Heat.mixtureDensity p X H y * score p X H y i * y j) =
      (1 : CovMatrix n) i j)
    {K : CovMatrix n} (hK : K.PosDef)
    (hcov : ∀ i j, (∫ y, Heat.mixtureDensity p X H y * y i * y j) = K i j) :
    (∫ y, Heat.mixtureDensity p X H y *
      ∑ i, (score p X H y i - (K⁻¹ *ᵥ coordinates y) i) ^ 2) =
      relativeFisher p X H K := by
  have h₁ : crossMoment volume (Heat.mixtureDensity p X H) (score p X H) coordinates = 1 :=
    Matrix.ext hibp
  have h₂ : crossMoment volume (Heat.mixtureDensity p X H) coordinates coordinates = K :=
    Matrix.ext hcov
  have hint := (hgg.sub_left (hgy.swap.mulVec_left K⁻¹)).sub_right
    ((hgy.mulVec_right K⁻¹).sub_left ((hyy.mulVec_left K⁻¹).mulVec_right K⁻¹))
  change (∫ y, Heat.mixtureDensity p X H y *
    ∑ i, ((score p X H y - K⁻¹ *ᵥ coordinates y) i) ^ 2) = _
  rw [← crossMoment_self_trace volume (Heat.mixtureDensity p X H)
    (fun y => score p X H y - K⁻¹ *ᵥ coordinates y) hint,
    score_matched_identity volume (Heat.mixtureDensity p X H) (score p X H) coordinates
      hgg hgy hyy h₁ hK h₂]
  rfl

/-- The capped Gaussian reference has relative score energy at most the
matching excess Fisher information plus four times the covariance tail. -/
theorem capped_score_energy_le
    (hgg : CrossIntegrable volume (Heat.mixtureDensity p X H) (score p X H) (score p X H))
    (hgy : CrossIntegrable volume (Heat.mixtureDensity p X H) (score p X H) coordinates)
    (hyy : CrossIntegrable volume (Heat.mixtureDensity p X H) coordinates coordinates)
    (hibp : ∀ i j, (∫ y, Heat.mixtureDensity p X H y * score p X H y i * y j) =
      (1 : CovMatrix n) i j)
    {K B : CovMatrix n} {w : ℝ}
    (hcov : ∀ i j, (∫ y, Heat.mixtureDensity p X H y * y i * y j) = K i j)
    (hB : B.PosDef) (hK : K.PosDef) (hBK : (K - B).PosSemidef)
    (hlower : (B - (1 / 2 : ℝ) • (1 : CovMatrix n)).PosSemidef)
    (htail : (K - B).trace ≤ w) :
    (∫ y, Heat.mixtureDensity p X H y *
      ∑ i, (score p X H y i - (B⁻¹ *ᵥ coordinates y) i) ^ 2) ≤
      relativeFisher p X H K + 4 * w := by
  have hint := (hgg.sub_left (hgy.swap.mulVec_left B⁻¹)).sub_right
    ((hgy.mulVec_right B⁻¹).sub_left ((hyy.mulVec_left B⁻¹).mulVec_right B⁻¹))
  change (∫ y, Heat.mixtureDensity p X H y *
    ∑ i, ((score p X H y - B⁻¹ *ᵥ coordinates y) i) ^ 2) ≤ _
  rw [← crossMoment_self_trace volume (Heat.mixtureDensity p X H)
    (fun y => score p X H y - B⁻¹ *ᵥ coordinates y) hint,
    fisher_residual_identity p X H hgg hgy hyy hibp hcov hB.isHermitian.inv]
  exact capped_reference_trace_le_of_half_le hB hK hBK hlower htail

theorem relativeFisher_segment_trace_bound {K S : CovMatrix n} {t : ℝ}
    (hcr : (fisher p X H - K⁻¹).PosSemidef)
    (hS : ((-(33 / 100 : ℝ) * t) • (1 : CovMatrix n) - S).PosSemidef) :
    ((fisher p X H - K⁻¹) * S).trace ≤ -(33 / 100 : ℝ) * t * relativeFisher p X H K := by
  simpa only [neg_mul, relativeFisher] using
    segment_trace_bound hcr (c := (33 / 100 : ℝ) * t) (by simpa only [neg_mul] using hS)

end Mixture

end Networks.HeatFlow
