import Networks.HeatFlowData
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Whole-space coordinate integration by parts. Integrability of the
primitive and its derivative replaces a boundary-limit hypothesis. -/

noncomputable section

namespace Networks.HeatFlow

open MeasureTheory
open Letters.Channel
open Heat Matrix

def coordinateSlice {n : ℕ} (x : Space n) (i : Fin n) (t : ℝ) : Space n :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)

@[simp] theorem coordinateSlice_self {n : ℕ} (x : Space n) (i : Fin n) :
    coordinateSlice x i (x i) = x := by
  simp [coordinateSlice]

@[simp] theorem coordinateSlice_apply {n : ℕ} (x : Space n) (i j : Fin n) (t : ℝ) :
    coordinateSlice x i t j = if j = i then t else x j := by
  simp [coordinateSlice, Function.update_apply]

theorem hasDerivAt_coordinateSlice_apply {n : ℕ} (x : Space n) (i j : Fin n) :
    HasDerivAt (fun t => coordinateSlice x i t j)
      (if j = i then 1 else 0) (x i) := by
  by_cases h : j = i
  · subst j; simpa using hasDerivAt_id' (x i)
  · simpa [h] using hasDerivAt_const (x i) (x j)

theorem hasDerivAt_componentScore_slice {n : ℕ} (H : CovMatrix n)
    (x z : Space n) (i j : Fin n) :
    HasDerivAt (fun t => componentScore H (coordinateSlice x i t - z) j)
      (H⁻¹ j i) (x i) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    ((hasDerivAt_coordinateSlice_apply x i k).sub_const (z k)).const_mul (H⁻¹ j k)
  simpa [componentScore, Matrix.mulVec, dotProduct] using hd

theorem hasDerivAt_quadratic_slice {n : ℕ} {A : CovMatrix n} (hA : A.IsHermitian)
    (x z : Space n) (i : Fin n) :
    HasDerivAt (fun t => quadratic A (coordinateSlice x i t - z))
      (2 * (A *ᵥ fun j => (x - z) j) i) (x i) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    ((hasDerivAt_coordinateSlice_apply x i j).sub_const (z j)).mul
      (HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
        ((hasDerivAt_coordinateSlice_apply x i k).sub_const (z k)).const_mul (A j k))
  simp only [coordinateSlice_self] at hd
  have hs : ∀ j, A j i = A i j := fun j => by simpa using hA.apply i j
  convert hd using 1
  · rfl
  · simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, hs, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem hasDerivAt_gaussianDensity_slice {n : ℕ} {H : CovMatrix n} (hH : H.PosDef)
    (x z : Space n) (i : Fin n) :
    HasDerivAt (fun t => gaussianDensity H (coordinateSlice x i t - z))
      (-gaussianDensity H (x - z) * componentScore H (x - z) i) (x i) := by
  have hd := (((hasDerivAt_quadratic_slice hH.inv.isHermitian x z i).neg.div_const 2).exp).const_mul
    (gaussianNormalizer H)
  convert hd using 1
  · rfl
  · simp [gaussianDensity, componentScore]
    ring

theorem hasDerivAt_mixtureDensity_slice {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (X : Ω → Space n) {H : CovMatrix n} (hH : H.PosDef)
    (x : Space n) (i : Fin n) :
    HasDerivAt (fun t => mixtureDensity p X H (coordinateSlice x i t))
      (pdfGrad p X H x i) (x i) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun ω (_ : ω ∈ Finset.univ) =>
    (hasDerivAt_gaussianDensity_slice hH x (X ω) i).const_mul (p ω)
  convert hd using 1
  · rfl
  · simp [pdfGrad, Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    ring

theorem hasDerivAt_pdfGrad_slice {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (X : Ω → Space n) {H : CovMatrix n} (hH : H.PosDef)
    (x : Space n) (i j : Fin n) :
    HasDerivAt (fun t => pdfGrad p X H (coordinateSlice x i t) j)
      (pdfHessian p X H x i j) (x i) := by
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) fun ω (_ : ω ∈ Finset.univ) =>
    ((hasDerivAt_gaussianDensity_slice hH x (X ω) i).const_mul (p ω)).mul
      (hasDerivAt_componentScore_slice H x (X ω) i j)).neg
  have hs : H⁻¹ j i = H⁻¹ i j := by simpa using hH.inv.isHermitian.apply i j
  convert hd using 1
  · rfl
  · simp only [coordinateSlice_self, pdfHessian, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    rw [hs]
    ring

/-- The whole-space FTC, transported through finite-product Fubini. -/
theorem integral_coordinate_derivative_eq_zero {n : ℕ} (i : Fin n)
    {f g : Space n → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ x, HasDerivAt (fun t => f (coordinateSlice x i t)) (g x) (x i)) :
    ∫ x, g x = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
    have he : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).comp
        (PiLp.volume_preserving_ofLp _)
    have hfi : Integrable (fun z => f (e.symm z)) :=
      (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
    have hgi : Integrable (fun z => g (e.symm z)) :=
      (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
    rw [← he.symm.integral_comp']
    change (∫ x, g (e.symm x) ∂(volume.prod volume)) = 0
    rw [integral_prod_symm _ hgi]
    apply integral_eq_zero_of_ae
    filter_upwards [hfi.prod_left_ae, hgi.prod_left_ae] with z hfz hgz
    apply integral_eq_zero_of_hasDerivAt_of_integrable _ hgz hfz
    intro t
    have ht := hd (e.symm (t, z))
    simpa [e, coordinateSlice, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.update_insertNth] using ht

theorem integral_pdfGrad_eq_zero {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (X : Ω → Space n) {H : CovMatrix n} (hH : H.PosDef)
    (i : Fin n) (hp : Integrable (mixtureDensity p X H))
    (hg : Integrable (fun x => pdfGrad p X H x i)) :
    ∫ x, pdfGrad p X H x i = 0 :=
  integral_coordinate_derivative_eq_zero i hp hg
    (fun x => hasDerivAt_mixtureDensity_slice p X hH x i)

theorem integral_pdfHessian_eq_zero {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (X : Ω → Space n) {H : CovMatrix n} (hH : H.PosDef)
    (i j : Fin n) (hg : Integrable (fun x => pdfGrad p X H x j))
    (hh : Integrable (fun x => pdfHessian p X H x i j)) :
    ∫ x, pdfHessian p X H x i j = 0 :=
  integral_coordinate_derivative_eq_zero i hg hh
    (fun x => hasDerivAt_pdfGrad_slice p X hH x i j)

theorem fisher_integrand_eq {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (X : Ω → Space n) {H : CovMatrix n} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (x : Space n) (i j : Fin n) :
    mixtureDensity p X H x * score p X H x i * score p X H x j =
      pdfGrad p X H x i * pdfGrad p X H x j / mixtureDensity p X H x := by
  have hn := (mixtureDensity_pos X hH hp hp1 x).ne'
  unfold score
  field_simp

theorem integral_coordinate_mul_log {n : ℕ} (i : Fin n)
    {f fi fj fij : Space n → ℝ} (hpos : ∀ x, f x ≠ 0)
    (hdi : ∀ x, HasDerivAt (fun t => f (coordinateSlice x i t)) (fi x) (x i))
    (hdij : ∀ x, HasDerivAt (fun t => fj (coordinateSlice x i t)) (fij x) (x i))
    (hg : Integrable (fun x => fj x * Real.log (f x)))
    (hh : Integrable (fun x => fij x * Real.log (f x)))
    (hf : Integrable (fun x => fi x * fj x / f x)) :
    (∫ x, fij x * Real.log (f x)) = -(∫ x, fi x * fj x / f x) := by
  have hz : (∫ x, fij x * Real.log (f x) + fi x * fj x / f x) = 0 := by
    apply integral_coordinate_derivative_eq_zero i hg (hh.add hf)
    intro x
    have hn : f (coordinateSlice x i (x i)) ≠ 0 := by
      rw [coordinateSlice_self]
      exact hpos x
    have hd := (hdij x).mul ((hdi x).log hn)
    convert hd using 1
    simp only [coordinateSlice_self, Pi.add_apply]
    ring
  rw [integral_add hh hf] at hz
  linarith

theorem integral_pdfHessian_mul_log {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (X : Ω → Space n) {H : CovMatrix n} (hH : H.PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (i j : Fin n)
    (hg : Integrable (fun x => pdfGrad p X H x j * Real.log (mixtureDensity p X H x)))
    (hh : Integrable (fun x => pdfHessian p X H x i j * Real.log (mixtureDensity p X H x)))
    (hf : Integrable (fun x => pdfGrad p X H x i * pdfGrad p X H x j /
      mixtureDensity p X H x)) :
    (∫ x, pdfHessian p X H x i j * Real.log (mixtureDensity p X H x)) =
      -fisher p X H i j := by
  have hfe : fisher p X H i j = ∫ x, pdfGrad p X H x i * pdfGrad p X H x j /
      mixtureDensity p X H x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => fisher_integrand_eq p X hH hp hp1 x i j)
  rw [hfe]
  exact integral_coordinate_mul_log i (fun x => (mixtureDensity_pos X hH hp hp1 x).ne')
    (fun x => hasDerivAt_mixtureDensity_slice p X hH x i)
    (fun x => hasDerivAt_pdfGrad_slice p X hH x i j) hg hh hf

theorem integral_pdfGrad_mul_coordinate {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (X : Ω → Space n) {H : CovMatrix n} (hH : H.PosDef)
    (i j : Fin n)
    (hp : Integrable (mixtureDensity p X H))
    (hp1 : ∫ x, mixtureDensity p X H x = 1)
    (hy : Integrable (fun x => mixtureDensity p X H x * x j))
    (hg : Integrable (fun x => pdfGrad p X H x i * x j)) :
    (∫ x, pdfGrad p X H x i * x j) = -(if j = i then 1 else 0 : ℝ) := by
  have hz : (∫ x, pdfGrad p X H x i * x j +
      mixtureDensity p X H x * (if j = i then 1 else 0)) = 0 := by
    apply integral_coordinate_derivative_eq_zero i hy
      (hg.add (hp.mul_const (if j = i then 1 else 0)))
    intro x
    convert (hasDerivAt_mixtureDensity_slice p X hH x i).mul
      (hasDerivAt_coordinateSlice_apply x i j) using 1
    simp only [coordinateSlice_self, Pi.add_apply]
  rw [integral_add hg (hp.mul_const _), integral_mul_const, hp1, one_mul] at hz
  linarith

theorem integral_score_mul_coordinate {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (X : Ω → Space n) {H : CovMatrix n} (hH : H.PosDef)
    (hw : ∀ ω, 0 ≤ p ω) (hw1 : ∑ ω, p ω = 1) (i j : Fin n)
    (hp : Integrable (mixtureDensity p X H))
    (hp1 : ∫ x, mixtureDensity p X H x = 1)
    (hy : Integrable (fun x => mixtureDensity p X H x * x j))
    (hg : Integrable (fun x => pdfGrad p X H x i * x j)) :
    (∫ x, mixtureDensity p X H x * score p X H x i * x j) =
      (if j = i then 1 else 0 : ℝ) := by
  simp_rw [mixtureDensity_mul_score X hH hw hw1, neg_mul, integral_neg]
  rw [integral_pdfGrad_mul_coordinate p X hH i j hp hp1 hy hg, neg_neg]

theorem integral_score_eq_zero {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (X : Ω → Space n) {H : CovMatrix n} (hH : H.PosDef)
    (hw : ∀ ω, 0 ≤ p ω) (hw1 : ∑ ω, p ω = 1) (i : Fin n)
    (hp : Integrable (mixtureDensity p X H))
    (hg : Integrable (fun x => pdfGrad p X H x i)) :
    (∫ x, mixtureDensity p X H x * score p X H x i) = 0 := by
  simp_rw [mixtureDensity_mul_score X hH hw hw1, integral_neg]
  rw [integral_pdfGrad_eq_zero p X hH i hp hg, neg_zero]

end Networks.HeatFlow
