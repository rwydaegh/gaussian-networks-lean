import Networks.HeatSpectral
import Networks.LupinMatrix

/-! A signed decomposition of the covariance change under spectral clipping. -/

noncomputable section

namespace Networks.Heat

open Matrix Unitary
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem one_sub_sq_psd {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (hV1 : (1 - V).PosSemidef) : (1 - V * V).PosSemidef := by
  let R := CFC.sqrt V
  have hR : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq
  have hR2 : R * R = V := CFC.sqrt_mul_sqrt_self V hV.nonneg
  convert hV1.add (hV1.conjTranspose_mul_mul_same R) using 1
  rw [hR, ← hR2]
  noncomm_ring

set_option maxHeartbeats 1000000 in
private theorem split_cross {A B U : Matrix ι ι ℝ} {t w : ℝ} (ht : 0 < t)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBt : (t • 1 - B).PosSemidef)
    (hU : U.PosSemidef) (hU1 : (1 - U).PosSemidef)
    (hAA : (A * A).trace ≤ w) (hAt : t * A.trace ≤ w) :
    ∃ P N : Matrix ι ι ℝ, P.PosSemidef ∧ N.PosSemidef ∧
      (A + B) * U * (A + B) - B * U * B = P - N ∧ P.trace + N.trace ≤ 3 * w := by
  let W : Matrix ι ι ℝ := t⁻¹ • B
  let G := U * W
  have hW : W.PosSemidef := hB.smul (inv_nonneg.mpr ht.le)
  have hW1 : (1 - W).PosSemidef := by
    have h := hBt.smul (inv_nonneg.mpr ht.le)
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h
    exact h
  have hg : (1 - G * Gᴴ).PosSemidef := by
    have h := (one_sub_sq_psd hU hU1).add
      ((one_sub_sq_psd hW hW1).conjTranspose_mul_mul_same U)
    convert h using 1
    simp only [G, conjTranspose_mul, hU.isHermitian.eq, hW.isHermitian.eq]
    noncomm_ring
  let K := A + Gᴴ * A * G
  let X := A * G + Gᴴ * A
  have hKp : (K + X).PosSemidef := by
    convert hA.conjTranspose_mul_mul_same (1 + G) using 1
    simp only [K, X, conjTranspose_add, conjTranspose_one]
    noncomm_ring
  have hKn : (K - X).PosSemidef := by
    convert hA.conjTranspose_mul_mul_same (1 - G) using 1
    simp only [K, X, conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  have hK : K.trace ≤ 2 * A.trace := by
    have h := Lupin.trace_product_nonneg hA hg
    rw [mul_sub, mul_one, trace_sub, ← mul_assoc, trace_mul_cycle] at h
    dsimp only [K]
    rw [trace_add]
    linarith
  have hAUA : (A * U * A).PosSemidef := by
    simpa only [hA.isHermitian.eq] using hU.conjTranspose_mul_mul_same A
  have hAu : (A * U * A).trace ≤ w := by
    have h := (hU1.conjTranspose_mul_mul_same A).trace_nonneg
    simp only [hA.isHermitian.eq, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, trace_sub] at h
    linarith
  have hX : t • X = A * U * B + B * U * A := by
    simp only [X, G, W, conjTranspose_smul, star_trivial, conjTranspose_mul, hB.isHermitian.eq,
      hU.isHermitian.eq, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
      mul_inv_cancel₀ ht.ne', one_smul, mul_assoc]
  refine ⟨(t / 2) • (K + X) + A * U * A, (t / 2) • (K - X),
    (hKp.smul (by positivity)).add hAUA, hKn.smul (by positivity), ?_, ?_⟩
  · calc
      _ = A * U * A + t • X := by rw [hX]; noncomm_ring
      _ = _ := by
        have he : (t / 2) • X + (t / 2) • X = t • X := by
          rw [← add_smul, add_halves]
        rw [← he, smul_add (t / 2) K X, smul_sub (t / 2) K X]
        abel
  · simp only [trace_add, trace_sub, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hK ht.le]

/-- A positive matrix below a diagonal covariance factors through the square
root of that covariance, including on coordinates of zero variance. -/
private theorem diagonal_factor {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (hHD : (diagonal d - H).PosSemidef) :
    ∃ U : Matrix ι ι ℝ, U.PosSemidef ∧ (1 - U).PosSemidef ∧
      H = diagonal (fun i => Real.sqrt (d i)) * U * diagonal (fun i => Real.sqrt (d i)) := by
  let R := diagonal fun i => Real.sqrt (d i)
  let J := diagonal fun i => (Real.sqrt (d i))⁻¹
  let U := J * H * J
  have hJ : Jᴴ = J := by simp [J]
  have hRJ : R * J = J * R := by
    simp only [R, J, diagonal_mul_diagonal, mul_comm]
  have hzero (i j : ι) (hj : d j = 0) : H i j = 0 := by
    have h1 := hH.diag_nonneg (i := j)
    have h2 : 0 ≤ (diagonal d - H) j j := hHD.diag_nonneg
    rw [Matrix.sub_apply, diagonal_apply_eq, hj, zero_sub, neg_nonneg] at h2
    have hjj : H j j = 0 := le_antisymm h2 h1
    have hmul := (hH.dotProduct_mulVec_zero_iff (x := Pi.single j (1 : ℝ))).mp (by
      simp [single_dotProduct, col, hjj])
    simpa [mulVec_single_one, col] using congrFun hmul i
  have hinv (i : ι) (hi : d i ≠ 0) : (Real.sqrt (d i))⁻¹ * Real.sqrt (d i) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hd i) (Ne.symm hi)))
  have hJd : (1 - J * diagonal d * J).PosSemidef := by
    dsimp only [J]
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one,
      diagonal_sub, posSemidef_diagonal_iff]
    intro i
    change 0 ≤ 1 - ((Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹)
    by_cases hi : d i = 0
    · simp [hi]
    · have he : (Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹ = 1 := calc
        _ = (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i)) ^ 2 * (Real.sqrt (d i))⁻¹ :=
          congrArg (fun x : ℝ => (Real.sqrt (d i))⁻¹ * x * (Real.sqrt (d i))⁻¹)
            (Real.sq_sqrt (hd i)).symm
        _ = ((Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) ^ 2 := by ring
        _ = 1 := by rw [hinv i hi]; norm_num
      rw [he, sub_self]
  refine ⟨U, ?_, ?_, ?_⟩
  · simpa only [U, hJ] using hH.conjTranspose_mul_mul_same J
  · have h := hJd.add (hHD.conjTranspose_mul_mul_same J)
    convert h using 1
    simp only [U, hJ]
    noncomm_ring
  · change H = R * (J * H * J) * R
    rw [show R * (J * H * J) * R = (R * J) * H * (J * R) by noncomm_ring, hRJ]
    ext i j
    simp only [R, J, diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : d i = 0
    · have hz : H i j = 0 := by
        rw [← hH.isHermitian.eq, conjTranspose_apply, star_trivial]
        exact hzero j i hi
      simp [hz]
    · by_cases hj : d j = 0
      · simp [hzero i j hj]
      · simp [hinv i hi, hinv j hj]

set_option maxHeartbeats 1000000 in
/-- The covariance change is a difference of two positive matrices whose
traces sum to at most three times the excess variance of the total covariance. -/
theorem clipCov_traceDecomposition {D H : Matrix ι ι ℝ} {q : ℝ} (hq : 0 < q)
    (hD : D.PosSemidef) (hH : H.PosSemidef) (hHD : (D - H).PosSemidef) :
    ∃ P N : Matrix ι ι ℝ, P.PosSemidef ∧ N.PosSemidef ∧
      H - clipCov q hD H = P - N ∧ P.trace + N.trace ≤ 3 * spectralExcess q hD := by
  let v := star hD.isHermitian.eigenvectorUnitary
  let e := conjStarAlgAut ℝ (Matrix ι ι ℝ) v
  let d := hD.isHermitian.eigenvalues
  let t := Real.sqrt q
  let f i := clipFactor q (d i)
  let b i := f i * Real.sqrt (d i)
  let a i := Real.sqrt (d i) - b i
  let Z := diagonal f
  let R := diagonal fun i => Real.sqrt (d i)
  let A := diagonal a
  let B := diagonal b
  have hd (i : ι) : 0 ≤ d i := hD.eigenvalues_nonneg i
  have ht : 0 < t := Real.sqrt_pos.2 hq
  have hpsd (M : Matrix ι ι ℝ) : (e M).PosSemidef ↔ M.PosSemidef :=
    spectral_conj_posSemidef v
  have htrace (M : Matrix ι ι ℝ) : (e M).trace = M.trace := spectral_conj_trace v M
  have heD : e D = diagonal d := hD.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have heH : (e H).PosSemidef := (hpsd H).2 hH
  have heHD : (diagonal d - e H).PosSemidef := by
    simpa only [map_sub, heD] using (hpsd (D - H)).2 hHD
  obtain ⟨U, hU, hU1, hfactor⟩ := diagonal_factor hd heH heHD
  change e H = R * U * R at hfactor
  have hez : e (clipZ q hD) = Z := clipZ_diag q hD
  have hb (i : ι) : 0 ≤ b i := mul_nonneg (clipFactor_nonneg q (d i)) (Real.sqrt_nonneg _)
  have ha (i : ι) : 0 ≤ a i := by
    apply sub_nonneg.mpr
    simpa only [b, one_mul] using
      mul_le_mul_of_nonneg_right (clipFactor_le_one hq.le (hd i)) (Real.sqrt_nonneg (d i))
  have hbSq (i : ι) : b i * b i = min (d i) q := by
    calc
      _ = f i * (Real.sqrt (d i) * Real.sqrt (d i)) * f i := by dsimp only [b]; ring
      _ = _ := by
        rw [Real.mul_self_sqrt (hd i)]
        exact clipFactor_mul_self hq.le (hd i)
  have hBt : (t • 1 - B).PosSemidef := by
    have hbcap (i : ι) : b i ≤ t := (sq_le_sq₀ (hb i) ht.le).mp (by
      change b i ^ 2 ≤ Real.sqrt q ^ 2
      rw [pow_two, hbSq, Real.sq_sqrt hq.le]
      exact min_le_right _ _)
    change (t • 1 - diagonal b).PosSemidef
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    change 0 ≤ t * 1 - b i
    simpa only [mul_one] using sub_nonneg.mpr (hbcap i)
  have hbounds (i : ι) :
      a i * a i ≤ max 0 (d i - q) ∧ t * a i ≤ max 0 (d i - q) := by
    by_cases hi : d i ≤ q
    · have hzero : a i = 0 := by simp [a, b, f, clipFactor, hi]
      simp [hzero]
    · have hi' := le_of_lt (lt_of_not_ge hi)
      have hb_eq : b i = t := (sq_eq_sq₀ (hb i) ht.le).mp (by
        change b i ^ 2 = Real.sqrt q ^ 2
        rw [pow_two, hbSq, min_eq_right hi', Real.sq_sqrt hq.le])
      have hsum : a i * a i + 2 * a i * b i = d i - q := by
        calc
          _ = (Real.sqrt (d i)) ^ 2 - b i * b i := by dsimp only [a]; ring
          _ = _ := by rw [Real.sq_sqrt (hd i), hbSq, min_eq_right hi']
      rw [max_eq_right (sub_nonneg.mpr hi'), ← hb_eq]
      constructor <;> linarith [mul_nonneg (ha i) (hb i), mul_nonneg (ha i) (ha i),
        mul_comm (b i) (a i)]
  have hA2 : (A * A).trace ≤ spectralExcess q hD := by
    simp only [A, diagonal_mul_diagonal, trace_diagonal, spectralExcess]
    exact Finset.sum_le_sum fun i _ => (hbounds i).1
  have hAt : t * A.trace ≤ spectralExcess q hD := by
    simp only [A, trace_diagonal, Finset.mul_sum, spectralExcess]
    exact Finset.sum_le_sum fun i _ => (hbounds i).2
  have hR : A + B = R := by
    simp only [A, B, R]
    funext i
    simp [a]
  have hZR : Z * R = B := diagonal_mul_diagonal _ _
  have hRZ : R * Z = B := by
    simp only [R, Z, B, b, diagonal_mul_diagonal, mul_comm]
  have heclip : e (clipCov q hD H) = B * U * B := by
    simp only [clipCov, map_mul, hez, hfactor]
    rw [show Z * (R * U * R) * Z = (Z * R) * U * (R * Z) by noncomm_ring, hZR, hRZ]
  obtain ⟨P, N, hP, hN, hsplit, hbound⟩ :=
    split_cross ht (posSemidef_diagonal_iff.2 ha) (posSemidef_diagonal_iff.2 hb)
      hBt hU hU1 hA2 hAt
  refine ⟨e.symm P, e.symm N, (hpsd _).mp ?_, (hpsd _).mp ?_, ?_, ?_⟩
  · simpa only [StarAlgEquiv.apply_symm_apply] using hP
  · simpa only [StarAlgEquiv.apply_symm_apply] using hN
  · have hm (M N : Matrix ι ι ℝ) : e (M - N) = e M - e N := map_sub e M N
    apply e.injective
    change e (H - clipCov q hD H) = e (e.symm P - e.symm N)
    rw [hm H _, hm (e.symm P) _, heclip, hfactor, e.apply_symm_apply, e.apply_symm_apply, ← hR]
    exact hsplit
  · rw [← htrace (e.symm P), ← htrace (e.symm N), e.apply_symm_apply, e.apply_symm_apply]
    exact hbound

end Networks.Heat
