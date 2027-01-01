import Networks.HeatSpectralTrace

/-!
# Ordinary trace norm on real symmetric matrices

The trace norm is the sum of the absolute eigenvalues. The positive and
negative spectral parts attain the minimum total trace of a positive
semidefinite decomposition.
-/

noncomputable section

namespace Networks.Heat

open Matrix Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X A B K C S D H : Matrix ι ι ℝ} {m q : ℝ}

/-- The ordinary trace norm of a real symmetric matrix. -/
def symmetricTraceNorm (hX : X.IsHermitian) : ℝ :=
  ∑ i, |hX.eigenvalues i|

theorem symmetricTraceNorm_le_trace_of_sub (hX : X.IsHermitian)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : X = A - B) :
    symmetricTraceNorm hX ≤ A.trace + B.trace := by
  let U := star hX.eigenvectorUnitary
  let e := conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have heX : e X = diagonal hX.eigenvalues := hX.conjStarAlgAut_star_eigenvectorUnitary
  have heA : (e A).PosSemidef := (spectral_conj_posSemidef U).2 hA
  have heB : (e B).PosSemidef := (spectral_conj_posSemidef U).2 hB
  have hdiag : diagonal hX.eigenvalues = e A - e B := by rw [← heX, h, map_sub]
  rw [← spectral_conj_trace U A, ← spectral_conj_trace U B, symmetricTraceNorm,
    trace, trace, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change |hX.eigenvalues i| ≤ e A i i + e B i i
  have hi := congrArg (fun M : Matrix ι ι ℝ => M i i) hdiag
  simp only [diagonal_apply_eq, Matrix.sub_apply] at hi
  rw [hi]
  have ha := heA.diag_nonneg (i := i)
  have hb := heB.diag_nonneg (i := i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem symmetricTraceNorm_decomposition (hX : X.IsHermitian) :
    ∃ P N : Matrix ι ι ℝ, P.PosSemidef ∧ N.PosSemidef ∧
      X = P - N ∧ P.trace + N.trace = symmetricTraceNorm hX := by
  let U := hX.eigenvectorUnitary
  let e := conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  let p (i : ι) := max 0 (hX.eigenvalues i)
  let n (i : ι) := max 0 (-hX.eigenvalues i)
  have hp (i : ι) : 0 ≤ p i := le_max_left _ _
  have hn (i : ι) : 0 ≤ n i := le_max_left _ _
  refine ⟨e (diagonal p), e (diagonal n),
    (spectral_conj_posSemidef U).2 (posSemidef_diagonal_iff.mpr hp),
    (spectral_conj_posSemidef U).2 (posSemidef_diagonal_iff.mpr hn), ?_, ?_⟩
  · have heX : X = e (diagonal hX.eigenvalues) := hX.spectral_theorem
    change X = e (diagonal p) - e (diagonal n)
    rw [← map_sub, diagonal_sub]
    refine heX.trans (congrArg (fun d => e (diagonal d)) ?_)
    funext i
    change hX.eigenvalues i = p i - n i
    dsimp [p, n]
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
  · change (conjStarAlgAut ℝ _ U (diagonal p)).trace +
      (conjStarAlgAut ℝ _ U (diagonal n)).trace = symmetricTraceNorm hX
    rw [spectral_conj_trace, spectral_conj_trace, trace_diagonal, trace_diagonal,
      ← Finset.sum_add_distrib, symmetricTraceNorm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [p, n]
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]

/-- A symmetric test bounded above and below by scalar multiples of the
identity pairs with a symmetric matrix at most at its trace norm. -/
theorem abs_trace_product_le_smul_symmetricTraceNorm (hX : X.IsHermitian)
    (hK₁ : (m • (1 : Matrix ι ι ℝ) - K).PosSemidef)
    (hK₂ : (m • (1 : Matrix ι ι ℝ) + K).PosSemidef) :
    |(K * X).trace| ≤ m * symmetricTraceNorm hX := by
  obtain ⟨P, N, hP, hN, hXeq, hpn⟩ := symmetricTraceNorm_decomposition hX
  have hP₁ := Lupin.trace_product_nonneg hK₁ hP
  have hP₂ := Lupin.trace_product_nonneg hK₂ hP
  have hN₁ := Lupin.trace_product_nonneg hK₁ hN
  have hN₂ := Lupin.trace_product_nonneg hK₂ hN
  simp only [sub_mul, add_mul, Matrix.smul_mul, one_mul, trace_sub, trace_add, trace_smul,
    smul_eq_mul] at hP₁ hP₂ hN₁ hN₂
  rw [← hpn, hXeq, mul_sub, trace_sub, mul_add]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem clipCov_sub_isHermitian (q : ℝ) (hD : D.PosSemidef) (hH : H.PosSemidef) :
    (H - clipCov q hD H).IsHermitian :=
  hH.isHermitian.sub (clipCov_posSemidef q hD hH).isHermitian

theorem clipCov_symmetricTraceNorm (hq : 0 < q) (hD : D.PosSemidef)
    (hH : H.PosSemidef) (hHD : (D - H).PosSemidef) :
    symmetricTraceNorm (clipCov_sub_isHermitian q hD hH) ≤ 3 * spectralExcess q hD := by
  obtain ⟨P, N, hP, hN, hPN, htr⟩ := clipCov_traceDecomposition hq hD hH hHD
  exact (symmetricTraceNorm_le_trace_of_sub _ hP hN hPN).trans htr

/-- The sum of the two covariance perturbations in ordinary trace norm
is bounded by six times the total excess. -/
theorem clipCov_pair_symmetricTraceNorm (hq : 0 < q) (hC : C.PosSemidef)
    (hS : S.PosSemidef) :
    let hD := hC.add hS
    symmetricTraceNorm (clipCov_sub_isHermitian q hD hC) +
      symmetricTraceNorm (clipCov_sub_isHermitian q hD hS) ≤ 6 * spectralExcess q hD := by
  dsimp only
  have hCD : (C + S - C).PosSemidef := by
    convert hS using 1
    abel
  have hSD : (C + S - S).PosSemidef := by
    convert hC using 1
    abel
  linarith only [clipCov_symmetricTraceNorm hq (hC.add hS) hC hCD,
    clipCov_symmetricTraceNorm hq (hC.add hS) hS hSD]

end Networks.Heat
