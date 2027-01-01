import Networks.LupinMatrix
import Mathlib.Order.Interval.Finset.Fin

/-! Ordered eigenvalue comparisons for covariance clipping. -/

noncomputable section

namespace Networks.Heat

open Matrix Unitary
open scoped MatrixOrder InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B H Z : Matrix ι ι ℝ}

private def basisSpan {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis κ ℝ E) (s : Finset κ) : Submodule ℝ E :=
  Submodule.span ℝ (b.toBasis '' (s : Set κ))

private theorem finrank_basisSpan {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis κ ℝ E) (s : Finset κ) :
    Module.finrank ℝ (basisSpan b s) = s.card := by
  classical
  unfold basisSpan
  rw [Set.image_eq_range]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (b.toBasis ∘ (Subtype.val : s → κ)))) =
    s.card
  rw [finrank_span_eq_card (b.toBasis.linearIndependent.comp _ Subtype.val_injective)]
  exact Fintype.card_coe s

private theorem repr_eq_zero_of_notMem {κ E : Type*} [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis κ ℝ E)
    {s : Finset κ} {x : E} (hx : x ∈ basisSpan b s) {i : κ} (hi : i ∉ s) :
    b.repr x i = 0 := by
  classical
  rw [← b.coe_toBasis_repr_apply]
  apply Finsupp.notMem_support_iff.mp
  intro hm
  exact hi (b.toBasis.repr_support_subset_of_mem_span (s : Set κ) hx hm)

private theorem spectral_quadratic_sub (hA : A.IsHermitian) (a : ℝ)
    (x : EuclideanSpace ℝ ι) :
    let b := (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
    ⟪x, A.toEuclideanLin x⟫_ℝ - a * ⟪x, x⟫_ℝ =
      ∑ i, (hA.eigenvalues₀ i - a) * (b.repr x i) ^ 2 := by
  let h := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := h.eigenvectorBasis finrank_euclideanSpace
  change ⟪x, A.toEuclideanLin x⟫_ℝ - a * ⟪x, x⟫_ℝ =
    ∑ i, (hA.eigenvalues₀ i - a) * (b.repr x i) ^ 2
  rw [← b.repr.inner_map_map x (A.toEuclideanLin x), ← b.repr.inner_map_map x x]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change b.repr (A.toEuclideanLin x) i * b.repr x i - a * (b.repr x i * b.repr x i) =
    (hA.eigenvalues₀ i - a) * (b.repr x i) ^ 2
  rw [h.eigenvectorBasis_apply_self_apply finrank_euclideanSpace x i]
  change hA.eigenvalues₀ i * (b.repr x i) * (b.repr x i) -
    a * (b.repr x i * b.repr x i) = _
  ring

/-- Decreasingly ordered eigenvalues are monotone in the Loewner order. -/
theorem eigenvalues₀_le_of_sub_posSemidef (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : (B - A).PosSemidef) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  classical
  by_contra! hlt
  let bA := (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  let bB := (isSymmetric_toEuclideanLin_iff.mpr hB).eigenvectorBasis finrank_euclideanSpace
  let S := basisSpan bA (Finset.Iic k)
  let T := basisSpan bB (Finset.Ici k)
  have hdis : Disjoint S T := by
    refine disjoint_iff_inf_le.mpr ?_
    intro x hx
    by_contra hx₀
    have hxne : x ≠ 0 := by simpa only [Submodule.mem_bot] using hx₀
    have ha := spectral_quadratic_sub hA (hA.eigenvalues₀ k) x
    have hb := spectral_quadratic_sub hB (hB.eigenvalues₀ k) x
    change ⟪x, A.toEuclideanLin x⟫_ℝ - hA.eigenvalues₀ k * ⟪x, x⟫_ℝ =
      ∑ i, (hA.eigenvalues₀ i - hA.eigenvalues₀ k) * (bA.repr x i) ^ 2 at ha
    change ⟪x, B.toEuclideanLin x⟫_ℝ - hB.eigenvalues₀ k * ⟪x, x⟫_ℝ =
      ∑ i, (hB.eigenvalues₀ i - hB.eigenvalues₀ k) * (bB.repr x i) ^ 2 at hb
    have hsumA : 0 ≤ ∑ i, (hA.eigenvalues₀ i - hA.eigenvalues₀ k) * (bA.repr x i) ^ 2 := by
      apply Finset.sum_nonneg
      intro i _
      by_cases hik : i ≤ k
      · exact mul_nonneg (sub_nonneg.mpr (hA.eigenvalues₀_antitone hik)) (sq_nonneg _)
      · rw [repr_eq_zero_of_notMem bA hx.1 (by simpa only [Finset.mem_Iic] using hik)]
        simp
    have hsumB : (∑ i, (hB.eigenvalues₀ i - hB.eigenvalues₀ k) * (bB.repr x i) ^ 2) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases hki : k ≤ i
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hB.eigenvalues₀_antitone hki)) (sq_nonneg _)
      · rw [repr_eq_zero_of_notMem bB hx.2 (by simpa only [Finset.mem_Ici] using hki)]
        simp
    have hform := h.dotProduct_mulVec_nonneg (WithLp.ofLp x)
    rw [sub_mulVec, dotProduct_sub, star_trivial] at hform
    have hquad : ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm _ (star (WithLp.ofLp x)), dotProduct_comm _ (star (WithLp.ofLp x))]
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial]
        using sub_nonneg.mp hform
    have hstrict := mul_lt_mul_of_pos_right hlt (real_inner_self_pos.mpr hxne)
    linarith
  have hdim := Submodule.finrank_add_finrank_le_of_disjoint hdis
  change Module.finrank ℝ (basisSpan bA (Finset.Iic k)) +
    Module.finrank ℝ (basisSpan bB (Finset.Ici k)) ≤
      Module.finrank ℝ (EuclideanSpace ℝ ι) at hdim
  rw [finrank_basisSpan, finrank_basisSpan, Fin.card_Iic, Fin.card_Ici, finrank_euclideanSpace] at hdim
  have := k.isLt
  omega

/-- The order comparison also holds in the original matrix indexing. -/
theorem eigenvalues_le_of_sub_posSemidef (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : (B - A).PosSemidef) (i : ι) : hA.eigenvalues i ≤ hB.eigenvalues i :=
  eigenvalues₀_le_of_sub_posSemidef hA hB h _

private theorem one_sub_sq_posSemidef (hZ : Z.PosSemidef) (hZ' : (1 - Z).PosSemidef) :
    (1 - Z * Z).PosSemidef := by
  let U := star hZ.isHermitian.eigenvectorUnitary
  let e := conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hp {J : Matrix ι ι ℝ} : (e J).PosSemidef ↔ J.PosSemidef :=
    (isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff
  have hdiag : e Z = diagonal hZ.isHermitian.eigenvalues := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      hZ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hu := hp.mpr hZ'
  rw [map_sub, map_one, hdiag, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff] at hu
  rw [← hp, map_sub, map_one, map_mul, hdiag, diagonal_mul_diagonal,
    ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  have hlo := hZ.eigenvalues_nonneg i
  have hhi : hZ.isHermitian.eigenvalues i ≤ 1 := sub_nonneg.mp (hu i)
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hhi hlo).trans (by simpa using hhi))

omit [DecidableEq ι] in
theorem covariance_contraction_posSemidef (hH : H.PosSemidef) (hZ : Z.PosSemidef) :
    (Z * H * Z).PosSemidef := by
  simpa only [hZ.isHermitian.eq] using hH.conjTranspose_mul_mul_same Z

/-- A positive contraction can only decrease each ordered covariance eigenvalue. -/
theorem covariance_contraction_eigenvalues_le (hH : H.PosSemidef) (hZ : Z.PosSemidef)
    (hZ' : (1 - Z).PosSemidef) (hH' : (Z * H * Z).PosSemidef) (i : ι) :
    hH'.isHermitian.eigenvalues i ≤ hH.isHermitian.eigenvalues i := by
  let R := CFC.sqrt H
  have hR : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hRR : R * R = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hK : (R * (Z * Z) * R).PosSemidef := by
    have hz : (Z * Z).PosSemidef := by
      simpa only [hZ.isHermitian.eq] using posSemidef_conjTranspose_mul_self Z
    simpa only [hR] using hz.conjTranspose_mul_mul_same R
  have hKH : (H - R * (Z * Z) * R).PosSemidef := by
    have hp := (one_sub_sq_posSemidef hZ hZ').conjTranspose_mul_mul_same R
    rwa [hR, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hRR] at hp
  have hchar : (Z * H * Z).charpoly = (R * (Z * Z) * R).charpoly := by
    rw [← hRR, ← Matrix.mul_assoc Z R R, Matrix.mul_assoc (Z * R) R Z,
      Matrix.charpoly_mul_comm (Z * R) (R * Z)]
    simp only [Matrix.mul_assoc]
  have he := (hH'.isHermitian.eigenvalues_eq_eigenvalues_iff hK.isHermitian).mpr hchar
  rw [he]
  exact eigenvalues_le_of_sub_posSemidef hK.isHermitian hH.isHermitian hKH i

theorem covariance_contraction_trace_le (hH : H.PosSemidef) (hZ : Z.PosSemidef)
    (hZ' : (1 - Z).PosSemidef) : (Z * H * Z).trace ≤ H.trace := by
  have hH' := covariance_contraction_posSemidef hH hZ
  rw [hH'.isHermitian.trace_eq_sum_eigenvalues, hH.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_le_sum fun i _ => covariance_contraction_eigenvalues_le hH hZ hZ' hH' i

private theorem threshold_trace_eq (T : ℝ) (hH : H.PosSemidef) :
    (Lupin.thresholdAt T hH * H).trace =
      ∑ i, Lupin.activeAt T (hH.isHermitian.eigenvalues i) * hH.isHermitian.eigenvalues i := by
  rw [Lupin.thresholdAt]
  conv_lhs =>
    arg 1
    arg 2
    rw [hH.isHermitian.spectral_theorem]
  rw [← map_mul, diagonal_mul_diagonal, conjStarAlgAut_apply,
    trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
  simp

/-- The original low-eigenvalue trace is bounded by the new low-eigenvalue trace
plus the decrease in total trace. -/
theorem threshold_dormancy (T : ℝ) (hH : H.PosSemidef) (hZ : Z.PosSemidef)
    (hZ' : (1 - Z).PosSemidef) (hH' : (Z * H * Z).PosSemidef) :
    ((1 - Lupin.thresholdAt T hH) * H).trace ≤
      ((1 - Lupin.thresholdAt T hH') * (Z * H * Z)).trace + (H.trace - (Z * H * Z).trace) := by
  have hactive : (Lupin.thresholdAt T hH' * (Z * H * Z)).trace ≤
      (Lupin.thresholdAt T hH * H).trace := by
    rw [threshold_trace_eq, threshold_trace_eq]
    apply Finset.sum_le_sum
    intro i _
    have hi := covariance_contraction_eigenvalues_le hH hZ hZ' hH' i
    have hnonneg := hH.eigenvalues_nonneg i
    unfold Lupin.activeAt
    split <;> split <;> simp only [zero_mul, one_mul] <;> linarith
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  linarith

end Networks.Heat
