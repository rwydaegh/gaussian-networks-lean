import Networks.HeatTransportDiagonal
import Networks.HeatTransportWhiten
import Networks.HeatFlowIntegrable

/-! The entropy derivative for an affine covariance path follows by a fixed
congruence that diagonalizes the covariance and its velocity. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Networks.HeatTransport

variable {Ω : Type} [Fintype Ω] {n : ℕ}

private theorem pushCov_mul (A B H : Cov n) :
    pushCov (A * B) H = pushCov A (pushCov B H) := by
  simp only [pushCov, Matrix.transpose_mul, Matrix.mul_assoc]

private theorem pushCov_one_left (H : Cov n) : pushCov 1 H = H := by
  simp [pushCov]

private theorem pushCov_inv_pushCov {A : Cov n} (ha : A.det ≠ 0) (H : Cov n) :
    pushCov A⁻¹ (pushCov A H) = H := by
  rw [← pushCov_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), pushCov_one_left]

private theorem pushCov_add_smul (A K B : Cov n) (r : ℝ) :
    pushCov A (K + r • B) = pushCov A K + r • pushCov A B := by
  simp [pushCov, Matrix.mul_add, Matrix.add_mul]

/-- A positive definite covariance and symmetric velocity are simultaneously
diagonalizable by an invertible congruence. -/
theorem exists_pushCov_one_diagonal {K B : Cov n} (hK : K.PosDef) (hB : B.IsHermitian) :
    ∃ (A : Cov n) (d : Fin n → ℝ), A.det ≠ 0 ∧ pushCov A K = 1 ∧
      pushCov A B = Matrix.diagonal d := by
  let W := whitener K
  let L := pushCov W B
  have hL : L.IsHermitian := by
    simpa [L, pushCov] using Matrix.isHermitian_mul_mul_conjTranspose W hB
  let U : Cov n := hL.eigenvectorUnitary
  let d := hL.eigenvalues
  have hUL : Uᵀ * U = 1 := by
    change (hL.eigenvectorUnitary : Cov n)ᵀ * (hL.eigenvectorUnitary : Cov n) = 1
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, Unitary.coe_star_mul_self]
  have hUdet : Uᵀ.det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hUL)
  have hspec : L = pushCov U (Matrix.diagonal d) := by
    have h := hL.spectral_theorem
    simpa [pushCov, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, d, U] using h
  refine ⟨Uᵀ * W, d, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hUdet (whitener_det_ne_zero hK)
  · rw [pushCov_mul, show pushCov W K = 1 from whitener_conjugate hK]
    simpa [pushCov] using hUL
  · rw [pushCov_mul]
    change pushCov Uᵀ L = _
    rw [hspec, ← pushCov_mul, hUL, pushCov_one_left]

private theorem trace_fisher_pushCov_velocity (q : Letters.Entropy.Law Ω) (X : Ω → Space n)
    {A H B : Cov n} (hA : A.det ≠ 0) (hH : H.PosDef) :
    (HeatFlow.fisher q.prob (fun ω => A.toEuclideanLin (X ω)) (pushCov A H) *
      pushCov A B).trace = (HeatFlow.fisher q.prob X H * B).trace := by
  let F := HeatFlow.fisher q.prob X H
  have hi := HeatFlow.crossIntegrable_score X hH q.nonneg q.total
  rw [fisher_pushCov q.prob X hA hH hi]
  change ((A⁻¹ᵀ * (F * A⁻¹)) * (A * B * Aᵀ)).trace = (F * B).trace
  calc
    _ = (A⁻¹ᵀ * ((F * A⁻¹ * A) * B) * Aᵀ).trace := by simp [Matrix.mul_assoc]
    _ = (A⁻¹ᵀ * (F * B) * Aᵀ).trace := by
      rw [Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hA)]
    _ = _ := by
      rw [Matrix.trace_mul_cycle, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.transpose_one, Matrix.one_mul]

private theorem hasDerivAt_h0_affine_fintype (q : Letters.Entropy.Law Ω) (X : Ω → Space n)
    {K B : Cov n} (hK : K.PosDef) (hB : B.IsHermitian) (u : ℝ) :
    HasDerivAt (fun r => Heat.h0 (Heat.mixtureDensity q.prob X (K + (r - u) • B)))
      (HeatFlow.fisher q.prob X K * B).trace u := by
  obtain ⟨A, d, hA, hKdiag, hBdiag⟩ := exists_pushCov_one_diagonal hK hB
  let Y := fun ω => A.toEuclideanLin (X ω)
  let N := fun r : ℝ => K + (r - u) • B
  let S := fun r : ℝ => fun i => 1 + (r - u) * d i
  have hS0 (i : Fin n) : S u i = 1 := by simp [S]
  have hN0 : N u = K := by simp [N]
  have hdiag (r : ℝ) : pushCov A (N r) = Matrix.diagonal (S r) := by
    dsimp only [N]
    rw [pushCov_add_smul, hKdiag, hBdiag, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
      ← Matrix.diagonal_add]
    rfl
  have hdS (i : Fin n) : HasDerivAt (fun r => S r i) (d i) u := by
    simpa [S] using ((((hasDerivAt_id u).sub_const u).mul_const (d i)).const_add 1)
  have hu : ∀ i, 0 < S u i := fun i => by rw [hS0]; norm_num
  have hSpos : ∀ᶠ r in 𝓝 u, ∀ i, 0 < S r i := by
    rw [Filter.eventually_all]
    intro i
    exact (hdS i).continuousAt.eventually (isOpen_Ioi.mem_nhds
      (show S u i ∈ Ioi (0 : ℝ) from hu i))
  have hd := (hasDerivAt_h0_diagonal q Y S d u hdS hu).sub_const (2 * Real.log |A.det|)
  have ht := trace_fisher_pushCov_velocity q X hA hK (B := B)
  rw [hBdiag, ← hN0, hdiag] at ht
  have htrace : (HeatFlow.fisher q.prob Y (Matrix.diagonal (S u)) * Matrix.diagonal d).trace =
      ∑ i, d i * HeatFlow.fisher q.prob Y (Matrix.diagonal (S u)) i i := by
    simp [Matrix.trace, Matrix.mul_diagonal, mul_comm]
  rw [show (fun ω => A.toEuclideanLin (X ω)) = Y from rfl, htrace, hN0] at ht
  rw [ht] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hSpos] with r hr
  have hN : (N r).PosDef := by
    have hAdet := isUnit_iff_ne_zero.mp
      (Matrix.isUnit_nonsing_inv_det A (isUnit_iff_ne_zero.mpr hA))
    have hBack := pushCov_posDef hAdet (Matrix.posDef_diagonal_iff.mpr hr)
    rwa [← hdiag, pushCov_inv_pushCov hA] at hBack
  have hm := Heat.mixtureDensity_integral X hN q.nonneg q.total
  have hi := HeatFlow.integrable_density_mul_neg_log X hN q.nonneg q.total
  have he := h0_pushCov X hA hN q.nonneg q.total hm hi
  rw [hdiag] at he
  change _ = Heat.h0 (Heat.mixtureDensity q.prob Y (Matrix.diagonal (S r))) - _
  linarith

/-- De Bruijn's identity for an affine covariance path with positive covariance
at the differentiation point. No positivity is needed away from a neighborhood
of that point. -/
theorem hasDerivAt_h0_affine {Λ : Type*} [Fintype Λ]
    (q : Letters.Entropy.Law Λ) (X : Λ → Space n)
    {K B : Cov n} (hK : K.PosDef) (hB : B.IsHermitian) (u : ℝ) :
    HasDerivAt (fun r => Heat.h0 (Heat.mixtureDensity q.prob X (K + (r - u) • B)))
      (HeatFlow.fisher q.prob X K * B).trace u := by
  let e := Fintype.equivFin Λ
  let w : Letters.Entropy.Law (Fin (Fintype.card Λ)) :=
    ⟨q.prob ∘ e.symm, fun i => q.nonneg (e.symm i),
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans q.total⟩
  let Y := X ∘ e.symm
  have hf (H : Cov n) : Heat.mixtureDensity w.prob Y H = Heat.mixtureDensity q.prob X H := by
    funext y
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hg (H : Cov n) (y : Space n) (i : Fin n) :
      HeatFlow.pdfGrad w.prob Y H y i = HeatFlow.pdfGrad q.prob X H y i := by
    unfold HeatFlow.pdfGrad
    congr 1
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hs (H : Cov n) (y : Space n) (i : Fin n) :
      HeatFlow.score w.prob Y H y i = HeatFlow.score q.prob X H y i := by
    simp only [HeatFlow.score, hg, hf]
  have hF (H : Cov n) : HeatFlow.fisher w.prob Y H = HeatFlow.fisher q.prob X H := by
    ext i j
    simp only [HeatFlow.fisher, hf, hs]
  simpa only [hf, hF] using hasDerivAt_h0_affine_fintype w Y hK hB u

end Networks.HeatTransport
