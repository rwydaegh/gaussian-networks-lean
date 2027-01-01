import Networks.DoveSigned
import Networks.DoveCorners
import Networks.DoveQuotient
import Networks.DoveTensor

/-! The signed-row test block contracts the original residual in normalized Frobenius norm. -/

namespace Networks.Dove

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

namespace SignedRow

variable {R : Type*} [Ring R] {k : ℕ}

private theorem soft_signed_signed (b : Bool) (x : R) : signed b (signed b x) = x := by
  cases b <;> simp [signed]

private theorem soft_mul_signed (b : Bool) (x y : R) :
    x * signed b y = signed b (x * y) := by
  cases b <;> simp [signed]

private theorem soft_signed_mul (b : Bool) (x y : R) :
    signed b x * y = signed b (x * y) := by
  cases b <;> simp [signed]

private theorem soft_bits_induction (P : Bits k → Prop) (hzero : P zeroBits)
    (hflip : ∀ i s, P s → P (flip i s)) (s : Bits k) : P s := by
  classical
  let bitsOf : Finset (Fin k) → Bits k := fun a i => decide (i ∈ a)
  have hall (a : Finset (Fin k)) : P (bitsOf a) := by
    induction a using Finset.induction_on with
    | empty =>
      have he : bitsOf ∅ = zeroBits := by
        funext j
        simp [bitsOf, zeroBits]
      rwa [he]
    | @insert i a hi ih =>
      have hins : bitsOf (insert i a) = flip i (bitsOf a) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [bitsOf, flip, hi]
        · simp [bitsOf, flip, hj]
      rw [hins]
      exact hflip i _ ih
  have hs : bitsOf (Finset.univ.filter fun i => s i = true) = s := by
    funext j
    cases hj : s j <;> simp [bitsOf, hj]
  rw [← hs]
  exact hall _

variable [StarRing R] (row : SignedRow R k)

private theorem soft_cross_rev (i j : Fin k) :
    row.Z.sign j * row.X.sign i = signed (decide (j = i)) (row.X.sign i * row.Z.sign j) := by
  rw [row.cross i j, show decide (j = i) = decide (i = j) by simp [eq_comm]]
  exact (soft_signed_signed _ _).symm

variable [Algebra ℚ R]

private theorem soft_X_flip (j : Fin k) (s : Bits k) :
    row.X.outcome (flip j s) = row.Z.sign j * row.X.outcome s * row.Z.sign j :=
  row.X.flip_outcome j s _ (row.Z.sign_sq j) (row.Z.sign_star j) (fun i => row.cross i j)

private theorem soft_Z_flip (j : Fin k) (u : Bits k) :
    row.Z.outcome (flip j u) = row.X.sign j * row.Z.outcome u * row.X.sign j :=
  row.Z.flip_outcome j u _ (row.X.sign_sq j) (row.X.sign_star j) (fun i => row.soft_cross_rev j i)

private theorem soft_compress (u : Bits k) :
    row.P * row.Z.outcome u * row.P = row.P * row.Z.outcome zeroBits * row.P := by
  induction u using soft_bits_induction with
  | hzero => rfl
  | hflip i u ih =>
    rw [row.soft_Z_flip]
    calc
      row.P * (row.X.sign i * row.Z.outcome u * row.X.sign i) * row.P =
          (row.P * row.X.sign i) * row.Z.outcome u * (row.X.sign i * row.P) := by
        simp only [mul_assoc]
      _ = row.P * row.Z.outcome u * row.P := by
        simp [P, row.X.outcome_mul_sign, row.X.sign_mul_outcome, zeroBits, signed]
      _ = _ := ih

private theorem soft_term (j : Fin k) (u : Bits k) :
    row.P * (row.Z.outcome u * row.B u) * row.P' j =
      ((row.P * row.Z.outcome zeroBits * row.P) * signed (u j) (row.B u)) *
        row.Z.sign j := by
  have hcomm : row.B u * row.P' j = row.P' j * row.B u :=
    (row.X.commute_outcome (row.B u) (fun i => row.X_B i u) (flip j zeroBits)).symm.eq
  have hPE : row.P * row.Z.outcome u * row.P' j =
      signed (u j) ((row.P * row.Z.outcome u * row.P) * row.Z.sign j) := by
    rw [P', row.soft_X_flip j zeroBits]
    calc
      row.P * row.Z.outcome u * (row.Z.sign j * row.X.outcome zeroBits * row.Z.sign j) =
          row.P * (row.Z.outcome u * row.Z.sign j) * row.P * row.Z.sign j := by
        simp only [P, mul_assoc]
      _ = _ := by rw [row.Z.outcome_mul_sign, soft_mul_signed, soft_signed_mul, soft_signed_mul]
  calc
    row.P * (row.Z.outcome u * row.B u) * row.P' j =
        (row.P * row.Z.outcome u * row.P' j) * row.B u := by simp only [mul_assoc, hcomm]
    _ = signed (u j) (((row.P * row.Z.outcome u * row.P) * row.Z.sign j) * row.B u) := by
      rw [hPE, soft_signed_mul]
    _ = signed (u j) (((row.P * row.Z.outcome u * row.P) * row.B u) * row.Z.sign j) := by
      simp only [mul_assoc, (row.Z_B j u).eq]
    _ = _ := by rw [← soft_signed_mul, ← soft_mul_signed, row.soft_compress]


private theorem soft_pdp'_factor (j : Fin k) :
    row.P * row.diagonal * row.P' j =
      ((row.P * row.Z.outcome zeroBits * row.P) * row.affine j) * row.Z.sign j := by
  simp only [diagonal, affine, Finset.mul_sum, Finset.sum_mul, row.soft_term]

private theorem opNorm_le_one_of_starMul {n : ℕ} {S : Mat n} (h : star S * S = 1) :
    opNorm S ≤ 1 := by
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self S
  change opNorm (star S * S) = opNorm S * opNorm S at hn
  rw [h] at hn
  apply (sq_le_one_iff₀ (opNorm_nonneg S)).mp
  rw [pow_two, ← hn]
  exact opNorm_one_le

private theorem left_mul_norm_le {n : ℕ} {A : Mat n} (hp : Projection A) (B : Mat n) :
    ‖A * B‖ ≤ ‖B‖ := by
  have hP : Capacity.Edge.IsProjection A :=
    ⟨by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hp.selfAdjoint, hp.idempotent⟩
  exact (frobenius_mul_le_op A B).trans
    (mul_le_of_le_one_left (norm_nonneg B) (projection_opNorm_le hP))

/-- The gate's tested block has no greater squared error than the full affine row. -/
theorem pdp'_sqNorm_le_affine {n : ℕ} (W : SignedRow (Mat n) k) (j : Fin k) :
    Capacity.Edge.sqNorm (W.P * W.diagonal * W.P' j) ≤ Capacity.Edge.sqNorm (W.affine j) := by
  have hnrm : ‖W.P * W.diagonal * W.P' j‖ ≤ ‖W.affine j‖ := by
    have hp : Projection W.P := ⟨W.X.outcome_star _, W.X.outcome_sq _⟩
    have he : Projection (W.Z.outcome zeroBits) := ⟨W.Z.outcome_star _, W.Z.outcome_sq _⟩
    have hs : opNorm (W.Z.sign j) ≤ 1 := by
      apply opNorm_le_one_of_starMul
      rw [W.Z.sign_star, W.Z.sign_sq]
    rw [W.soft_pdp'_factor, mul_assoc (W.P * W.Z.outcome zeroBits), mul_assoc W.P]
    exact (frobenius_mul_le_op_right _ _).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) hs).trans <|
      (left_mul_norm_le hp _).trans ((left_mul_norm_le he _).trans (left_mul_norm_le hp _))
  by_cases hn : n = 0
  · subst n
    simp [Capacity.Edge.sqNorm, Capacity.Edge.tau]
  · have hs := pow_le_pow_left₀ (norm_nonneg _) hnrm 2
    rw [frobenius_norm_sq_eq_dim_mul_sqNorm, frobenius_norm_sq_eq_dim_mul_sqNorm] at hs
    exact (mul_le_mul_iff_right₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0 : ℝ) < n)).mp hs

end SignedRow

/-- The amplification preserves normalized Frobenius errors because it
preserves the adjoint, products, and normalized trace. -/
theorem MagicBank.sqNorm_amp {m d n : ℕ} (B : MagicBank m d n) (A : Mat d) :
    Capacity.Edge.sqNorm (B.amp A) = Capacity.Edge.sqNorm A := by
  simp only [Capacity.Edge.sqNorm, ← conjTranspose_eq_transpose_of_trivial,
    ← star_eq_conjTranspose]
  rw [← map_star, ← map_mul, B.tau_amp]

end
end Networks.Dove
