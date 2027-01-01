import Networks.LupinMatrix

/-! The projected covariance energy of the two interference resolvents. -/

noncomputable section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Networks.Heat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Energy of the columns of a matrix in the quadratic form of a covariance. -/
def crossEnergy (K X : Matrix ι ι ℝ) : ℝ :=
  (Xᴴ * K * X).trace

omit [DecidableEq ι] in
theorem crossEnergy_nonneg {K X : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    0 ≤ crossEnergy K X :=
  (hK.conjTranspose_mul_mul_same X).trace_nonneg

private theorem crossEnergy_cov_add (K H X : Matrix ι ι ℝ) :
    crossEnergy (K + H) X = crossEnergy K X + crossEnergy H X := by
  simp [crossEnergy, mul_add, add_mul, trace_add]

omit [DecidableEq ι] in
private theorem crossEnergy_cov_mono {K T X : Matrix ι ι ℝ}
    (h : K ≤ T) : crossEnergy K X ≤ crossEnergy T X := by
  apply sub_nonneg.mp
  simpa only [crossEnergy, mul_sub, sub_mul, trace_sub] using
    (crossEnergy_nonneg (X := X) (Matrix.le_iff.mp h))

private theorem crossEnergy_add_le {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (X Y : Matrix ι ι ℝ) :
    crossEnergy K (X + Y) ≤ 2 * (crossEnergy K X + crossEnergy K Y) := by
  have h := crossEnergy_nonneg (X := X - Y) hK
  simp only [crossEnergy, conjTranspose_add, conjTranspose_sub, mul_add, add_mul,
    mul_sub, sub_mul, trace_add, trace_sub] at h ⊢
  linarith

omit [DecidableEq ι] in
private theorem crossEnergy_smul (t : ℝ) (K X : Matrix ι ι ℝ) :
    crossEnergy K (t • X) = t ^ 2 * crossEnergy K X := by
  simp only [crossEnergy, conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

omit [DecidableEq ι] in
private theorem dot_self_eq_norm_sq (x : ι → ℝ) :
    x ⬝ᵥ x = ‖(EuclideanSpace.equiv ι ℝ).symm x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, pow_two]

theorem cross_mul_conjTranspose_le_smul_one {X : Matrix ι ι ℝ} {a : ℝ}
    (ha : ‖X‖ ≤ a) : X * Xᴴ ≤ a ^ 2 • 1 := by
  have ha₀ : 0 ≤ a := (norm_nonneg X).trans ha
  apply Matrix.le_iff.mpr
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((PosSemidef.one.smul (sq_nonneg a)).isHermitian.sub
      (posSemidef_self_mul_conjTranspose X).isHermitian) ?_
  intro x
  have hcross : x ⬝ᵥ ((X * Xᴴ) *ᵥ x) = (Xᴴ *ᵥ x) ⬝ᵥ (Xᴴ *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec]
    simp only [conjTranspose_eq_transpose_of_trivial, mulVec_transpose]
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    one_mulVec, smul_eq_mul, hcross, dot_self_eq_norm_sq]
  have h := Matrix.l2_opNorm_mulVec Xᴴ ((EuclideanSpace.equiv ι ℝ).symm x)
  change ‖(EuclideanSpace.equiv ι ℝ).symm (Xᴴ *ᵥ x)‖ ≤ _ at h
  have hnorm : ‖Xᴴ‖ = ‖X‖ := by rw [← star_eq_conjTranspose, norm_star]
  rw [hnorm] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha₀ (norm_nonneg _))).mpr h'
  rw [mul_pow] at hs
  exact sub_nonneg.mpr hs

private theorem conjTranspose_mul_le_smul_one {X : Matrix ι ι ℝ} {a : ℝ}
    (ha : ‖X‖ ≤ a) : Xᴴ * X ≤ a ^ 2 • 1 := by
  simpa only [conjTranspose_conjTranspose] using
    (cross_mul_conjTranspose_le_smul_one (X := Xᴴ) (by rwa [← star_eq_conjTranspose, norm_star]))

private theorem crossEnergy_mul_right {K X Y : Matrix ι ι ℝ} {a : ℝ}
    (hK : K.PosSemidef) (ha : ‖Y‖ ≤ a) :
    crossEnergy K (X * Y) ≤ a ^ 2 * crossEnergy K X := by
  have hrot : crossEnergy K (X * Y) = ((Xᴴ * K * X) * (Y * Yᴴ)).trace := by
    simpa only [crossEnergy, conjTranspose_mul, mul_assoc] using
      (trace_mul_comm Yᴴ (Xᴴ * K * X * Y))
  rw [hrot, crossEnergy]
  have h := Lupin.trace_product_nonneg (hK.conjTranspose_mul_mul_same X)
    (Matrix.le_iff.mp (cross_mul_conjTranspose_le_smul_one ha))
  simp only [mul_sub, Matrix.mul_smul, mul_one, trace_sub, trace_smul, smul_eq_mul] at h
  linarith

private theorem crossEnergy_mul_left {K X Y : Matrix ι ι ℝ} {a : ℝ}
    (hK : K ≤ 1) (ha : ‖X‖ ≤ a) :
    crossEnergy K (X * Y) ≤ a ^ 2 * crossEnergy (1 : Matrix ι ι ℝ) Y := by
  have h := star_left_conjugate_le_conjugate hK X
  simp only [star_eq_conjTranspose, mul_one] at h
  have h' := crossEnergy_cov_mono (X := Y) (h.trans (conjTranspose_mul_le_smul_one ha))
  simpa only [crossEnergy, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, mul_assoc] using h'

private theorem cross_mul_self_le_smul {K : Matrix ι ι ℝ} {a : ℝ}
    (hK : K.PosSemidef) (hKle : K ≤ a • 1) : K * K ≤ a • K := by
  let R := CFC.sqrt K
  have hR : Rᴴ = R := (CFC.sqrt_nonneg K).posSemidef.isHermitian.eq
  have hsq : R * R = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  have h := (Matrix.le_iff.mp hKle).conjTranspose_mul_mul_same R
  rw [hR, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hsq] at h
  have hrkr : R * K * R = K * K := calc
    _ = (R * R) * (R * R) := by rw [← hsq]; simp only [mul_assoc]
    _ = _ := by rw [hsq]
  rw [hrkr] at h
  exact Matrix.le_iff.mpr h

theorem cross_mul_self_le {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (hKle : K ≤ 1) :
    K * K ≤ K := by
  simpa only [one_smul] using cross_mul_self_le_smul (a := 1) hK (by simpa using hKle)

/-- An upper bound for the real operator norm from the positive semidefinite order. -/
theorem cross_opNorm_le_of_psd_le_smul_one {K : Matrix ι ι ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hK : K.PosSemidef) (hKle : K ≤ a • 1) : ‖K‖ ≤ a := by
  have haa : Kᴴ * K ≤ a ^ 2 • 1 := by
    rw [hK.isHermitian.eq]
    refine (cross_mul_self_le_smul hK hKle).trans (Matrix.le_iff.mpr ?_)
    simpa only [pow_two, smul_smul, smul_sub] using (Matrix.le_iff.mp hKle).smul ha
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro v
  let x := (EuclideanSpace.equiv ι ℝ) v
  change ‖(EuclideanSpace.equiv ι ℝ).symm (K *ᵥ x)‖ ≤ a * ‖v‖
  have h := (Matrix.le_iff.mp haa).dotProduct_mulVec_nonneg x
  have hcross : x ⬝ᵥ ((Kᴴ * K) *ᵥ x) = (K *ᵥ x) ⬝ᵥ (K *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial,
      vecMul_transpose]
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    one_mulVec, smul_eq_mul, hcross, dot_self_eq_norm_sq, x] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow]
  exact sub_nonneg.mp h

private theorem crossEnergy_mul_cov {K Y : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (hKle : K ≤ 1) :
    crossEnergy (1 : Matrix ι ι ℝ) (K * Y) ≤ crossEnergy K Y := by
  simpa only [crossEnergy, conjTranspose_mul, mul_one, hK.isHermitian.eq, mul_assoc] using
    (crossEnergy_cov_mono (X := Y) (cross_mul_self_le hK hKle))

omit [DecidableEq ι] in
private theorem crossEnergy_projector {K E : Matrix ι ι ℝ} (hE : E.IsHermitian)
    (hEE : E * E = E) : crossEnergy K E = (E * K).trace := by
  rw [crossEnergy, hE.eq, trace_mul_cycle, hEE]

private theorem crossEnergy_one (K : Matrix ι ι ℝ) : crossEnergy K 1 = K.trace := by
  simp [crossEnergy]

private theorem projector_norm_le_one {E : Matrix ι ι ℝ} (hE : E.IsHermitian)
    (hEE : E * E = E) : ‖E‖ ≤ 1 := by
  have h : ‖E‖ ^ 2 = ‖E‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose, hE.eq, hEE]
  nlinarith [norm_nonneg E]

private theorem crossEnergy_tail {H E X : Matrix ι ι ℝ} {a : ℝ}
    (hH : H.PosSemidef) (hE : E.IsHermitian) (hEE : E * E = E) (ha : ‖X‖ ≤ a) :
    crossEnergy H (X * E) ≤ a ^ 2 * H.trace := by
  calc
    _ ≤ crossEnergy H X := by
      simpa using crossEnergy_mul_right (X := X) hH (projector_norm_le_one hE hEE)
    _ ≤ _ := by
      simpa only [one_mul, crossEnergy_one] using crossEnergy_mul_right (X := 1) hH ha

/-- Resolvent subtraction with a scaled perturbation. -/
theorem cross_resolvent_sub (D K : Matrix ι ι ℝ) (t : ℝ)
    (hD : IsUnit D.det) (hDK : IsUnit (D + t • K).det) :
    (D + t • K)⁻¹ - D⁻¹ = (-t) • ((D + t • K)⁻¹ * K * D⁻¹) := by
  calc
    _ = (D + t • K)⁻¹ * (D - (D + t • K)) * D⁻¹ := by
      rw [mul_sub, sub_mul, mul_assoc _ D D⁻¹, Matrix.mul_nonsing_inv _ hD, mul_one,
        Matrix.nonsing_inv_mul _ hDK, one_mul]
    _ = _ := by
      rw [sub_add_cancel_left, ← neg_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Inversion reverses the positive semidefinite order on positive definite real matrices. -/
theorem cross_inv_antitone_of_posDef {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let D := B - A
  let R := A⁻¹
  let M := B⁻¹
  have hD : D.PosSemidef := Matrix.le_iff.mp hAB
  have hAR : A * R = 1 := A.mul_nonsing_inv hA.det_pos.ne'.isUnit
  have hRA : R * A = 1 := A.nonsing_inv_mul hA.det_pos.ne'.isUnit
  have hBM : B * M = 1 := B.mul_nonsing_inv hB.det_pos.ne'.isUnit
  have hMB : M * B = 1 := B.nonsing_inv_mul hB.det_pos.ne'.isUnit
  have h1 : M * D * R = R - M := by
    dsimp only [D]
    rw [mul_sub, sub_mul, hMB, mul_assoc M A R, hAR, mul_one, one_mul]
  have h2 : R * D * M = R - M := by
    dsimp only [D]
    rw [mul_sub, sub_mul, hRA, mul_assoc R B M, hBM, mul_one, one_mul]
  have hM : M.IsHermitian := hB.inv.isHermitian
  have hpart1 : (M * D * M).PosSemidef := by
    simpa only [hM.eq] using hD.conjTranspose_mul_mul_same M
  have hpart2 : (M * D * R * D * M).PosSemidef := by
    simpa only [conjTranspose_mul, hM.eq, hD.isHermitian.eq, mul_assoc] using
      hA.inv.posSemidef.conjTranspose_mul_mul_same (D * M)
  apply Matrix.le_iff.mpr
  change (R - M).PosSemidef
  have hsplit : R - M = M * D * M + M * D * R * D * M := calc
    _ = R * D * M := h2.symm
    _ = M * D * M + (R - M) * D * M := by noncomm_ring
    _ = _ := by rw [← h1]
  rw [hsplit]
  exact hpart1.add hpart2

set_option maxHeartbeats 1500000 in
/-- Uniform projected energy for the first and second powers of the perturbed resolvent.
The covariance cap contributes through its operator norm and the omitted covariance
contributes through its trace. -/
theorem cross_resolvent_projected_energy {T K E M R : Matrix ι ι ℝ} {t : ℝ}
    (hK : K.PosSemidef) (hTK : (T - K).PosSemidef) (hKle : K ≤ 1)
    (hE : E.IsHermitian) (hEE : E * E = E) (hRE : Commute R E)
    (hM : ‖M‖ ≤ 2) (hR : ‖R‖ ≤ 2) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hres : M - R = (-t) • (M * K * R)) :
    crossEnergy T (M * E) ≤ 544 * (E * T).trace + 16 * (T - K).trace ∧
    crossEnergy T (M ^ 2 * E) ≤ 544 * (E * T).trace + 16 * (T - K).trace := by
  have hM2 : ‖M ^ 2‖ ≤ 4 := by
    calc
      _ ≤ ‖M‖ ^ 2 := norm_pow_le' M (by decide : 0 < 2)
      _ ≤ _ := by nlinarith [norm_nonneg M]
  have hR2 : ‖R ^ 2‖ ≤ 4 := by
    calc
      _ ≤ ‖R‖ ^ 2 := norm_pow_le' R (by decide : 0 < 2)
      _ ≤ _ := by nlinarith [norm_nonneg R]
  have hbase := crossEnergy_nonneg (X := E) hK
  have hr1 : crossEnergy K (R * E) ≤ 4 * crossEnergy K E := by
    rw [hRE.eq]
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using crossEnergy_mul_right (X := E) hK hR
  have hr2 : crossEnergy K (R ^ 2 * E) ≤ 16 * crossEnergy K E := by
    rw [(hRE.pow_left 2).eq]
    simpa only [show (4 : ℝ)^2 = 16 by norm_num] using crossEnergy_mul_right (X := E) hK hR2
  have hprod {X Y : Matrix ι ι ℝ} {a : ℝ} (ha : ‖X‖ ≤ a) :
      crossEnergy K (X * (K * Y)) ≤ a ^ 2 * crossEnergy K Y :=
    (crossEnergy_mul_left hKle ha).trans <|
      mul_le_mul_of_nonneg_left (crossEnergy_mul_cov hK hKle) (sq_nonneg _)
  have ht (X : Matrix ι ι ℝ) :
      crossEnergy K ((-t) • X) ≤ crossEnergy K X := by
    rw [crossEnergy_smul]
    exact mul_le_of_le_one_left (crossEnergy_nonneg hK) (by nlinarith)
  have heq1 : M * E = R * E + (-t) • (M * (K * (R * E))) := by
    have := congrArg (· * E) hres
    simp only [sub_mul, Matrix.smul_mul, mul_assoc] at this
    exact eq_add_of_sub_eq' this
  have hdiff : M ^ 2 - R ^ 2 = M * (M - R) + (M - R) * R := by
    simp only [pow_two, mul_sub, sub_mul]
    abel
  have heq2 : M ^ 2 * E = R ^ 2 * E +
      (-t) • ((M ^ 2 * (K * (R * E))) + M * (K * (R ^ 2 * E))) := by
    have h := congrArg (· * E) (show M ^ 2 - R ^ 2 = _ from hdiff.trans (by rw [hres]))
    simp only [sub_mul, add_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, pow_two,
      mul_assoc] at h ⊢
    exact eq_add_of_sub_eq' h
  have hb1 : crossEnergy K (M * E) ≤ 544 * crossEnergy K E := by
    rw [heq1]
    have h := crossEnergy_add_le hK (R * E) ((-t) • (M * (K * (R * E))))
    have hp := hprod (Y := R * E) hM
    have ht' := ht (M * (K * (R * E)))
    linarith
  have hb2 : crossEnergy K (M ^ 2 * E) ≤ 544 * crossEnergy K E := by
    rw [heq2]
    let U := M ^ 2 * (K * (R * E))
    let V := M * (K * (R ^ 2 * E))
    change crossEnergy K (R ^ 2 * E + (-t) • (U + V)) ≤ _
    have h := crossEnergy_add_le hK (R ^ 2 * E) ((-t) • (U + V))
    have ht' := ht (U + V)
    have hUV := crossEnergy_add_le hK U V
    have hu : crossEnergy K U ≤ 16 * crossEnergy K (R * E) := by
      simpa only [U, show (4 : ℝ)^2 = 16 by norm_num] using hprod (Y := R * E) hM2
    have hv : crossEnergy K V ≤ 4 * crossEnergy K (R ^ 2 * E) := by
      simpa only [V, show (2 : ℝ)^2 = 4 by norm_num] using hprod (Y := R ^ 2 * E) hM
    linarith
  have hend (X : Matrix ι ι ℝ) (hX : ‖X‖ ≤ 4)
      (hX' : crossEnergy K (X * E) ≤ 544 * crossEnergy K E) :
      crossEnergy T (X * E) ≤ 544 * (E * T).trace + 16 * (T - K).trace := by
    have ht' := crossEnergy_tail hTK hE hEE hX
    have hmono := crossEnergy_cov_mono (X := E) (Matrix.le_iff.mpr hTK)
    rw [crossEnergy_projector hE hEE, crossEnergy_projector hE hEE] at hmono
    rw [crossEnergy_projector hE hEE] at hX'
    have hsum : T = K + (T - K) := by abel
    calc
      _ = crossEnergy K (X * E) + crossEnergy (T - K) (X * E) := by
        nth_rewrite 1 [hsum]
        exact crossEnergy_cov_add _ _ _
      _ ≤ _ := by linarith
  exact ⟨hend M (hM.trans (by norm_num)) hb1, hend (M ^ 2) hM2 hb2⟩

end Networks.Heat
