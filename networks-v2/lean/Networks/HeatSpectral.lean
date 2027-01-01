import Networks.LupinMatrix

/-!
# Spectral clipping of the input covariances

All traces are ordinary traces. The separate cap replaces eigenvalues of one
covariance by their minima with the cap. The joint cap uses the same contraction
on both covariances, chosen from the eigenbasis of their sum.
-/

noncomputable section

namespace Networks.Heat

open Matrix Unitary
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C D H B R : Matrix ι ι ℝ} {q s : ℝ}

theorem spectral_conj_posSemidef (U : Matrix.unitaryGroup ι ℝ) {A : Matrix ι ι ℝ} :
    (conjStarAlgAut ℝ _ U A).PosSemidef ↔ A.PosSemidef :=
  (isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff

theorem spectral_conj_trace (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (conjStarAlgAut ℝ _ U A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

omit [Fintype ι] in
private theorem spectral_smul_one (a : ℝ) :
    a • (1 : Matrix ι ι ℝ) = diagonal (fun _ => a) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · rw [Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, diagonal_apply_ne _ h]

/-- The covariance obtained by capping each eigenvalue at \`q\`. -/
abbrev spectralCap (q : ℝ) (hD : D.PosSemidef) : Matrix ι ι ℝ :=
  Lupin.spectralCap q hD

/-- The total eigenvalue excess over \`q\`. -/
def spectralExcess (q : ℝ) (hD : D.PosSemidef) : ℝ :=
  ∑ i, max 0 (hD.isHermitian.eigenvalues i - q)

theorem spectralCap_diag (q : ℝ) (hD : D.PosSemidef) :
    conjStarAlgAut ℝ _ (star hD.isHermitian.eigenvectorUnitary) (spectralCap q hD) =
      diagonal (fun i => min (hD.isHermitian.eigenvalues i) q) := by
  unfold spectralCap Lupin.spectralCap
  rw [← conjStarAlgAut_symm, StarAlgEquiv.symm_apply_apply]

theorem spectralCap_posSemidef (hq : 0 ≤ q) (hD : D.PosSemidef) :
    (spectralCap q hD).PosSemidef := by
  unfold spectralCap Lupin.spectralCap
  rw [spectral_conj_posSemidef, posSemidef_diagonal_iff]
  exact fun i => le_min (hD.eigenvalues_nonneg i) hq

theorem spectralCap_le_identity (q : ℝ) (hD : D.PosSemidef) :
    (q • (1 : Matrix ι ι ℝ) - spectralCap q hD).PosSemidef := by
  rw [← spectral_conj_posSemidef (star hD.isHermitian.eigenvectorUnitary), map_sub,
    map_smul, map_one, spectralCap_diag, spectral_smul_one, diagonal_sub,
    posSemidef_diagonal_iff]
  exact fun i => sub_nonneg.mpr (min_le_right _ _)

theorem spectralCap_le (q : ℝ) (hD : D.PosSemidef) :
    (D - spectralCap q hD).PosSemidef := by
  rw [← spectral_conj_posSemidef (star hD.isHermitian.eigenvectorUnitary), map_sub,
    hD.isHermitian.conjStarAlgAut_star_eigenvectorUnitary, spectralCap_diag,
    diagonal_sub, posSemidef_diagonal_iff]
  exact fun i => sub_nonneg.mpr (min_le_left _ _)

theorem spectralExcess_nonneg (q : ℝ) (hD : D.PosSemidef) :
    0 ≤ spectralExcess q hD :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem trace_sub_spectralCap (q : ℝ) (hD : D.PosSemidef) :
    (D - spectralCap q hD).trace = spectralExcess q hD := by
  rw [← spectral_conj_trace (star hD.isHermitian.eigenvectorUnitary), map_sub,
    hD.isHermitian.conjStarAlgAut_star_eigenvectorUnitary, spectralCap_diag,
    diagonal_sub, trace_diagonal, spectralExcess]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  rcases le_total (hD.isHermitian.eigenvalues i) q with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

/-- A covariance dominated by the sum of a capped part and a positive residual
has total excess at most the trace of the residual. -/
theorem spectralExcess_le_trace (hD : D.PosSemidef)
    (hB : (q • (1 : Matrix ι ι ℝ) - B).PosSemidef) (hR : R.PosSemidef)
    (hdom : (B + R - D).PosSemidef) :
    spectralExcess q hD ≤ R.trace := by
  let U := star hD.isHermitian.eigenvectorUnitary
  let e := conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have heD : e D = diagonal (fun i => hD.isHermitian.eigenvalues i) := by
    simpa [e, U, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hD.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hb : (q • (1 : Matrix ι ι ℝ) - e B).PosSemidef := by
    simpa only [e, map_sub, map_smul, map_one] using (spectral_conj_posSemidef U).2 hB
  have hr : (e R).PosSemidef := (spectral_conj_posSemidef U).2 hR
  have hd : (e B + e R - e D).PosSemidef := by
    simpa only [e, map_sub, map_add] using (spectral_conj_posSemidef U).2 hdom
  rw [← spectral_conj_trace U, spectralExcess, trace]
  apply Finset.sum_le_sum
  intro i _
  rw [spectral_smul_one] at hb
  have hbi := hb.diag_nonneg (i := i)
  have hdi := hd.diag_nonneg (i := i)
  rw [heD] at hdi
  simp only [Matrix.sub_apply, diagonal_apply_eq] at hbi
  simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_eq] at hdi
  change max 0 (hD.isHermitian.eigenvalues i - q) ≤ e R i i
  exact max_le (hr.diag_nonneg (i := i)) (by linarith)

theorem spectralExcess_mono (q : ℝ) (hH : H.PosSemidef) (hD : D.PosSemidef)
    (hHD : (D - H).PosSemidef) :
    spectralExcess q hH ≤ spectralExcess q hD := by
  rw [← trace_sub_spectralCap q hD]
  apply spectralExcess_le_trace hH (spectralCap_le_identity q hD) (spectralCap_le q hD)
  simpa only [add_sub_cancel] using hHD

/-- The scalar by which a joint eigendirection is rescaled under clipping. -/
def clipFactor (q s : ℝ) : ℝ := if s ≤ q then 1 else Real.sqrt (q / s)

theorem clipFactor_nonneg (q s : ℝ) : 0 ≤ clipFactor q s := by
  unfold clipFactor
  split
  · norm_num
  · exact Real.sqrt_nonneg _

theorem clipFactor_le_one (hq : 0 ≤ q) (_hs : 0 ≤ s) : clipFactor q s ≤ 1 := by
  unfold clipFactor
  split
  · exact le_rfl
  · rename_i h
    have hs' : 0 < s := hq.trans_lt (lt_of_not_ge h)
    simpa only [Real.sqrt_one] using
      (Real.sqrt_le_sqrt ((div_le_iff₀ hs').2 (by linarith)) :
        Real.sqrt (q / s) ≤ Real.sqrt 1)

theorem clipFactor_mul_self (hq : 0 ≤ q) (hs : 0 ≤ s) :
    clipFactor q s * s * clipFactor q s = min s q := by
  by_cases h : s ≤ q
  · simp [clipFactor, h]
  · have hs' : 0 < s := hq.trans_lt (lt_of_not_ge h)
    rw [clipFactor, ite_eq_right h, min_eq_right (le_of_not_ge h)]
    calc
      _ = Real.sqrt (q / s) ^ 2 * s := by ring
      _ = q := by rw [Real.sq_sqrt (div_nonneg hq hs), div_mul_cancel₀ _ hs'.ne']

/-- The common positive contraction for the two input covariances. -/
def clipZ (q : ℝ) (hD : D.PosSemidef) : Matrix ι ι ℝ :=
  conjStarAlgAut ℝ _ hD.isHermitian.eigenvectorUnitary
    (diagonal (fun i => clipFactor q (hD.isHermitian.eigenvalues i)))

theorem clipZ_diag (q : ℝ) (hD : D.PosSemidef) :
    conjStarAlgAut ℝ _ (star hD.isHermitian.eigenvectorUnitary) (clipZ q hD) =
      diagonal (fun i => clipFactor q (hD.isHermitian.eigenvalues i)) := by
  rw [clipZ, ← conjStarAlgAut_symm, StarAlgEquiv.symm_apply_apply]

theorem clipZ_posSemidef (q : ℝ) (hD : D.PosSemidef) : (clipZ q hD).PosSemidef := by
  rw [clipZ, spectral_conj_posSemidef, posSemidef_diagonal_iff]
  exact fun i => clipFactor_nonneg q (hD.isHermitian.eigenvalues i)

theorem clipZ_le_one (hq : 0 ≤ q) (hD : D.PosSemidef) :
    (1 - clipZ q hD).PosSemidef := by
  rw [← spectral_conj_posSemidef (star hD.isHermitian.eigenvectorUnitary), map_sub,
    map_one, clipZ_diag, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
  exact fun i => sub_nonneg.mpr (clipFactor_le_one hq (hD.eigenvalues_nonneg i))

theorem clipZ_opNorm_le_one (hq : 0 ≤ q) (hD : D.PosSemidef) :
    ‖clipZ q hD‖ ≤ 1 := by
  simp only [clipZ, conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_of_nonneg (clipFactor_nonneg q _)]
  exact clipFactor_le_one hq (hD.eigenvalues_nonneg i)

theorem clipZ_sq_le_one (hq : 0 ≤ q) (hD : D.PosSemidef) :
    (1 - clipZ q hD * clipZ q hD).PosSemidef := by
  rw [← spectral_conj_posSemidef (star hD.isHermitian.eigenvectorUnitary), map_sub,
    map_one, map_mul, clipZ_diag, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub,
    posSemidef_diagonal_iff]
  intro i
  have hn := clipFactor_nonneg q (hD.isHermitian.eigenvalues i)
  have hl := clipFactor_le_one hq (hD.eigenvalues_nonneg i)
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hl hn).trans (by simpa only [one_mul] using hl))

/-- Apply the common contraction to one covariance. -/
def clipCov (q : ℝ) (hD : D.PosSemidef) (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  clipZ q hD * H * clipZ q hD

theorem clipCov_posSemidef (q : ℝ) (hD : D.PosSemidef) (hH : H.PosSemidef) :
    (clipCov q hD H).PosSemidef := by
  simpa only [clipCov, (clipZ_posSemidef q hD).isHermitian.eq] using
    hH.conjTranspose_mul_mul_same (clipZ q hD)

theorem clipCov_self (hq : 0 ≤ q) (hD : D.PosSemidef) :
    clipCov q hD D = spectralCap q hD := by
  let e := conjStarAlgAut ℝ (Matrix ι ι ℝ) (star hD.isHermitian.eigenvectorUnitary)
  apply e.injective
  change conjStarAlgAut ℝ _ (star hD.isHermitian.eigenvectorUnitary) (clipCov q hD D) = _
  change _ = conjStarAlgAut ℝ _ (star hD.isHermitian.eigenvectorUnitary) (spectralCap q hD)
  rw [clipCov, map_mul, map_mul, clipZ_diag,
    hD.isHermitian.conjStarAlgAut_star_eigenvectorUnitary, spectralCap_diag,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
    clipFactor_mul_self hq (hD.eigenvalues_nonneg i)

theorem clipCov_add (q : ℝ) (hD : D.PosSemidef) (A B : Matrix ι ι ℝ) :
    clipCov q hD (A + B) = clipCov q hD A + clipCov q hD B := by
  rw [clipCov, mul_add, add_mul, clipCov, clipCov]

theorem clipCov_trace_le (hq : 0 ≤ q) (hD : D.PosSemidef) (hH : H.PosSemidef) :
    (clipCov q hD H).trace ≤ H.trace := by
  have h := Lupin.trace_product_nonneg hH (clipZ_sq_le_one hq hD)
  rw [mul_sub, mul_one, trace_sub] at h
  rw [clipCov, trace_mul_cycle, trace_mul_comm (clipZ q hD * clipZ q hD)]
  exact sub_nonneg.mp h

theorem clipCov_pair (hq : 0 ≤ q) {S : Matrix ι ι ℝ} (hC : C.PosSemidef) (hS : S.PosSemidef) :
    let hD := hC.add hS
    clipCov q hD C + clipCov q hD S = spectralCap q hD := by
  dsimp only
  rw [← clipCov_add, clipCov_self hq]

theorem clipCov_pair_excess (hq : 0 ≤ q) {S : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hS : S.PosSemidef) :
    let hD := hC.add hS
    C.trace - (clipCov q hD C).trace + (S.trace - (clipCov q hD S).trace) =
      spectralExcess q hD := by
  dsimp only
  rw [← trace_sub_spectralCap, trace_sub, ← clipCov_pair hq hC hS, trace_add, trace_add]
  ring

theorem clipCov_le_cap (hq : 0 ≤ q) (hD : D.PosSemidef)
    (hHD : (D - H).PosSemidef) :
    (spectralCap q hD - clipCov q hD H).PosSemidef := by
  rw [← clipCov_self hq hD]
  simpa only [clipCov, mul_sub, sub_mul, (clipZ_posSemidef q hD).isHermitian.eq] using
    hHD.conjTranspose_mul_mul_same (clipZ q hD)

theorem clipCov_le_identity (hq : 0 ≤ q) (hD : D.PosSemidef)
    (hHD : (D - H).PosSemidef) :
    (q • (1 : Matrix ι ι ℝ) - clipCov q hD H).PosSemidef := by
  rw [← sub_add_sub_cancel _ (spectralCap q hD)]
  exact (spectralCap_le_identity q hD).add (clipCov_le_cap hq hD hHD)

theorem thresholdAt_commute (T : ℝ) (hC : C.PosSemidef) :
    Commute (Lupin.thresholdAt T hC) C := by
  let e := conjStarAlgAut ℝ (Matrix ι ι ℝ) (star hC.isHermitian.eigenvectorUnitary)
  have he : e (Lupin.thresholdAt T hC) =
      diagonal (fun i => Lupin.activeAt T (hC.isHermitian.eigenvalues i)) := by
    unfold e Lupin.thresholdAt
    rw [← conjStarAlgAut_symm, StarAlgEquiv.symm_apply_apply]
  have hc : e C = diagonal (fun i => hC.isHermitian.eigenvalues i) :=
    hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  apply e.injective
  simp only [map_mul]
  change e (Lupin.thresholdAt T hC) * e C = e C * e (Lupin.thresholdAt T hC)
  rw [he, hc, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

end Networks.Heat
