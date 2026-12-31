import Capacity.LengthDefs
import Capacity.LogDet
import Capacity.Operational

/-! An operator-norm estimate for the Gaussian rate, uniform in the word length. -/

noncomputable section

namespace Capacity.LengthGrid
open Matrix Unitary
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

private theorem norm_lift_le_two (H : Channel) (k : ℕ)
    (M : Matrix (Fin H.d) (Fin H.d) ℚ) (hM : ‖H.realLink M‖ ≤ 2) :
    ‖H.lift k M‖ ≤ 2 := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  apply H.lift_bound k M (by norm_num)
  intro y
  exact ((H.realLink M).toEuclideanLin.toContinuousLinearMap.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg y))

private theorem transfer_dist (H : Channel) (k : ℕ)
    (M : Matrix (Fin H.d) (Fin H.d) ℚ) (hM : ‖H.realLink M‖ ≤ 2)
    {A B : Mat (H.d*k)} {e : ℝ} (he : ‖A - B‖ ≤ e) :
    ‖H.transfer k M A - H.transfer k M B‖ ≤ 4 * e := by
  let L := H.lift k M
  have hL : ‖L‖ ≤ 2 := norm_lift_le_two H k M hM
  have hLt : ‖Lᵀ‖ ≤ 2 := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  change ‖L * A * Lᵀ - L * B * Lᵀ‖ ≤ 4 * e
  rw [← sub_mul, ← mul_sub]
  calc
    ‖L * (A - B) * Lᵀ‖ ≤ ‖L * (A - B)‖ * ‖Lᵀ‖ := l2_opNorm_mul _ _
    _ ≤ (2 * e) * 2 := by
      exact mul_le_mul ((l2_opNorm_mul _ _).trans
        (mul_le_mul hL he (norm_nonneg _) (by norm_num))) hLt
        (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans he))
    _ = _ := by ring

private theorem inverse_noise_norm {n : ℕ} {B : Mat n} (hB : B.PosSemidef) :
    ‖(1 + B)⁻¹‖ ≤ 1 := by
  let U := hB.isHermitian.eigenvectorUnitary
  let E := conjStarAlgAut ℝ (Mat n) (star U)
  let x := hB.isHermitian.eigenvalues
  have hEB : E B = diagonal x := hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  let r (i : Fin n) := (1 + x i)⁻¹
  have hr (i : Fin n) : 1 ≤ 1 + x i := le_add_of_nonneg_right (hB.eigenvalues_nonneg i)
  have hinv : (1 + B)⁻¹ = E.symm (diagonal r) := by
    apply inv_eq_right_inv
    apply E.injective
    change E ((1 + B) * E.symm (diagonal r)) = E 1
    rw [map_mul, map_one, E.apply_symm_apply, map_add, map_one, hEB, ← diagonal_one,
      diagonal_add, diagonal_mul_diagonal]
    congr 1
    funext i
    change (1 + x i) * (1 + x i)⁻¹ = 1
    exact mul_inv_cancel₀ (zero_lt_one.trans_le (hr i)).ne'
  have hnorm (A : Mat n) : ‖E A‖ = ‖A‖ := by
    simp only [E, conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  rw [← hnorm, hinv, E.apply_symm_apply, l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hr i)))]
  exact inv_le_one_of_one_le₀ (hr i)

private theorem abs_trace_le {n : ℕ} (A : Mat n) : |A.trace| ≤ (n : ℝ) * ‖A‖ := by
  have hdiag (i : Fin n) : |A i i| ≤ ‖A‖ := by
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i 1)
    have hx : ‖x‖ = 1 := by simp [x]
    have h := PiLp.norm_apply_le
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ x.ofLp)) i
    have hm := A.l2_opNorm_mulVec x
    rw [hx, mul_one] at hm
    simpa [x, Matrix.mulVec_single_one, Matrix.col_apply, Real.norm_eq_abs] using h.trans hm
  calc
    |A.trace| ≤ ∑ i, |A i i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin n, ‖A‖ := Finset.sum_le_sum fun i _ => hdiag i
    _ = _ := by simp

private theorem log_noise_dist {n : ℕ} {A B : Mat n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {r : ℝ}
    (hr : ‖A - B‖ ≤ r) (hs : r ≤ 1 / 2) :
    |Real.log (1 + A).det - Real.log (1 + B).det| ≤ 2 * (n : ℝ) * r := by
  have hbase : (1 : Mat n) ≤ 1 + B := le_add_of_nonneg_right hB.nonneg
  have hexp := LogDet.log_det_expansion hbase (hA.isHermitian.sub hB.isHermitian) (hr.trans hs)
  rw [show 1 + B + (A - B) = 1 + A by abel, Fintype.card_fin] at hexp
  have hlin : |(((1 + B)⁻¹) * (A - B)).trace| ≤ (n : ℝ) * ‖A - B‖ := by
    refine (abs_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact (l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (inverse_noise_norm hB))
  have hsq : 2 * ‖A - B‖ ^ 2 ≤ ‖A - B‖ := by
    nlinarith [mul_nonneg (norm_nonneg (A - B))
      (show 0 ≤ 1 - 2 * ‖A - B‖ by linarith)]
  calc
    _ ≤ |Real.log (1 + A).det - Real.log (1 + B).det -
           (((1 + B)⁻¹) * (A - B)).trace| + |(((1 + B)⁻¹) * (A - B)).trace| := by
      convert abs_add_le (Real.log (1 + A).det - Real.log (1 + B).det -
        (((1 + B)⁻¹) * (A - B)).trace) ((((1 + B)⁻¹) * (A - B)).trace) using 2
      ring
    _ ≤ 2 * (n : ℝ) * ‖A - B‖ ^ 2 + (n : ℝ) * ‖A - B‖ := add_le_add hexp hlin
    _ ≤ 2 * (n : ℝ) * ‖A - B‖ := by
      nlinarith only [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

private theorem log_detRatio_eq (H : Channel) {k : ℕ} {A B : Mat (H.d*k)}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Real.log (H.detRatio k A B) =
      Real.log (1 + (H.transfer k H.h11 A + H.transfer k H.h12 B)).det +
      Real.log (1 + (H.transfer k H.h21 A + H.transfer k H.h22 B)).det -
      (Real.log (1 + H.transfer k H.h12 B).det +
       Real.log (1 + H.transfer k H.h21 A).det) := by
  obtain ⟨hb, hc⟩ := H.interference_det_pos hA hB
  have ha := one_pos.trans_le (Channel.det_noise_ge_one
    ((H.transfer_psd H.h11 hA).add (H.transfer_psd H.h12 hB)))
  have hd := one_pos.trans_le (Channel.det_noise_ge_one
    ((H.transfer_psd H.h21 hA).add (H.transfer_psd H.h22 hB)))
  simp only [Channel.detRatio, add_assoc]
  rw [Real.log_div (mul_pos ha hd).ne' (mul_pos hb hc).ne',
    Real.log_mul ha.ne' hd.ne', Real.log_mul hb.ne' hc.ne']

/-- Perturbing both input covariances by at most `e` increases the normalized
Gaussian rate by at most `100 * e`, independently of the word length. -/
theorem rate_perturbation {alphabet : Finset ℚ} {w : ℕ} {fixed : ∀ d : ℕ, Fin d → ℚ}
    {c : ℚ} {i : Input} (hi : Family alphabet w fixed c i) {k : ℕ} (hk : 0 < k)
    {e : ℝ} (he : 0 < e) (hsmall : e ≤ 1 / 100) {S T U V : Mat (i.channel.d*k)}
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hSU : ‖S - U‖ ≤ e) (hTV : ‖T - V‖ ≤ e) :
    i.channel.gaussianRate k S T ≤ i.channel.gaussianRate k U V + 100 * e := by
  let H := i.channel
  have hdist (a : Fin 4) {A B : Mat (H.d*k)} (hAB : ‖A - B‖ ≤ e) :=
    transfer_dist H k (H.link a) (hi.op_norm_le a) hAB
  have h11 : ‖H.transfer k H.h11 S - H.transfer k H.h11 U‖ ≤ 4 * e := hdist 0 hSU
  have h12 : ‖H.transfer k H.h12 T - H.transfer k H.h12 V‖ ≤ 4 * e := hdist 1 hTV
  have h21 : ‖H.transfer k H.h21 S - H.transfer k H.h21 U‖ ≤ 4 * e := hdist 2 hSU
  have h22 : ‖H.transfer k H.h22 T - H.transfer k H.h22 V‖ ≤ 4 * e := hdist 3 hTV
  have hadd {A B C D : Mat (H.d*k)} (hAC : ‖A - C‖ ≤ 4 * e) (hBD : ‖B - D‖ ≤ 4 * e) :
      ‖A + B - (C + D)‖ ≤ 8 * e := by
    rw [show A + B - (C + D) = (A - C) + (B - D) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hAC hBD).trans_eq (by ring))
  have ha := log_noise_dist
    ((H.transfer_psd H.h11 hS).add (H.transfer_psd H.h12 hT))
    ((H.transfer_psd H.h11 hU).add (H.transfer_psd H.h12 hV)) (hadd h11 h12) (by linarith)
  have hd := log_noise_dist
    ((H.transfer_psd H.h21 hS).add (H.transfer_psd H.h22 hT))
    ((H.transfer_psd H.h21 hU).add (H.transfer_psd H.h22 hV)) (hadd h21 h22) (by linarith)
  have hb := log_noise_dist (H.transfer_psd H.h12 hT) (H.transfer_psd H.h12 hV)
    h12 (by linarith)
  have hc := log_noise_dist (H.transfer_psd H.h21 hS) (H.transfer_psd H.h21 hU)
    h21 (by linarith)
  change H.gaussianRate k S T ≤ H.gaussianRate k U V + 100 * e
  have hp := H.normalization_pos hi.dim_pos hk
  unfold Channel.gaussianRate
  rw [add_comm _ (100 * e), ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hp,
    log_detRatio_eq H hS hT, log_detRatio_eq H hU hV]
  rw [Nat.cast_mul] at ha hb hc hd
  have hn : 0 ≤ e * (H.d : ℝ) * k := by positivity
  linarith only [(abs_le.mp ha).2, (abs_le.mp hd).2, (abs_le.mp hb).1,
    (abs_le.mp hc).1, hn]

end Capacity.LengthGrid
