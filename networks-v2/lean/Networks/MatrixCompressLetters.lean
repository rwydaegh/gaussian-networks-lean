import Networks.DoveCompress
import Networks.DoveOrthogonal
import Networks.MatrixClockSpectral
import Networks.MatrixRound

/-! Exact letter types in the actual finite-dimensional projection corner. -/

noncomputable section

namespace Networks.MatrixCompress

open Matrix MatrixClock
open scoped Matrix Matrix.Norms.Frobenius
variable {N : ℕ} {P : Mat N}

theorem contraction_iff (X : Mat N) : Contraction X ↔ Dove.IsContraction X :=
  (Dove.isContraction_iff_norm_le_one X).symm

theorem unitary_contraction (U : unitary (Mat N)) : Contraction (U : Mat N) := by
  apply (contraction_iff _).mpr
  apply Dove.IsOrthogonal.isContraction
  change (U : Mat N)ᵀ * (U : Mat N) = 1
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self U

theorem contraction_extend (c : GraphCorner.Coordinates P)
    (X : Mat c.dim) (hX : Contraction X) : Contraction (c.extend X) := by
  change opNorm (c.extend X) ≤ 1
  have he (d : ℕ) (Y : Mat d) : Dove.opNorm Y = opNorm Y :=
    (Matrix.l2_opNorm_toEuclideanCLM Y).symm
  rw [← he]
  exact (Dove.opNorm_extend_le c X).trans (by rwa [he])

theorem contraction_compress (c : GraphCorner.Coordinates P)
    (X : Mat N) (hX : Contraction X) : Contraction (c.compress X) := by
  change opNorm (c.compress X) ≤ 1
  have he (d : ℕ) (Y : Mat d) : Dove.opNorm Y = opNorm Y :=
    (Matrix.l2_opNorm_toEuclideanCLM Y).symm
  rw [← he]
  exact (Dove.opNorm_compress_le c X).trans (by rwa [he])

@[simp] theorem compress_extend (c : GraphCorner.Coordinates P) (X : Mat c.dim) :
    c.compress (c.extend X) = X := by
  dsimp only [GraphCorner.Coordinates.compress, GraphCorner.Coordinates.extend]
  calc
    _ = (c.basisᵀ * c.basis) * X * (c.basisᵀ * c.basis) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [c.isometry, one_mul, mul_one]

theorem extend_injective (c : GraphCorner.Coordinates P) : Function.Injective c.extend :=
  Function.LeftInverse.injective (compress_extend c)

theorem range_projection (c : GraphCorner.Coordinates P) : Capacity.Edge.IsProjection P := by
  rw [← c.extend_one]
  exact c.extend_projection ⟨transpose_one, one_mul _⟩

theorem compress_transpose (c : GraphCorner.Coordinates P) (X : Mat N) :
    c.compress Xᵀ = (c.compress X)ᵀ := by
  simp only [GraphCorner.Coordinates.compress, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- The two positive-contraction constraints pass directly to the corner. -/
theorem compress_positive (c : GraphCorner.Coordinates P) (X : Mat N)
    (hX : X.PosSemidef) (hcX : (1 - X).PosSemidef) :
    (c.compress X).PosSemidef ∧ (1 - c.compress X).PosSemidef := by
  refine ⟨c.compress_posSemidef hX, ?_⟩
  simpa only [c.compress_sub, c.compress_one] using c.compress_posSemidef hcX

/-- Exact projection rounding in the actual corner, with trace and distance
bounds in the ambient, unnormalized Frobenius convention. -/
theorem exists_rounded_projection (c : GraphCorner.Coordinates P)
    (D : Mat N) (hD : Capacity.Edge.IsProjection D) :
    ∃ B : Mat c.dim, Capacity.Edge.IsProjection B ∧
      ‖c.extend B - P * D * P‖ ≤ ‖P * D - D * P‖ ∧
      |B.trace - (P * D * P).trace| ≤ 2 * ‖(1 - P) * D * P‖ ^ 2 := by
  have hP := range_projection c
  obtain ⟨F, hF, hPF, hFP, ht, hs⟩ := MatrixRound.exists_compression_projection_sq P D hP hD
  let B := c.compress F
  have he : c.extend B = F := by rw [show B = c.compress F from rfl, c.extend_compress, hPF, hFP]
  have hB : Capacity.Edge.IsProjection B := by
    constructor <;> apply extend_injective c
    · rw [c.extend_transpose, he, hF.1]
    · rw [c.extend_mul, he, hF.2]
  refine ⟨B, hB, ?_, ?_⟩
  · rw [he, norm_sub_rev F (P * D * P)]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs).trans
      (projection_letter_leakage hP D).1
  · rw [← c.trace_extend B, he, abs_sub_comm]
    exact ht

/-- Polar rounding in every finite size, including a singular input or a
zero-dimensional coordinate space. -/
theorem exists_unitary_rounding (X : Mat N) :
    ∃ U : unitary (Mat N), ‖(U : Mat N) - X‖ ≤ ‖Xᵀ * X - 1‖ := by
  obtain ⟨U, hU, hdist⟩ := Dove.exists_orthogonal_rounding X
  have hu : star U * U = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using (show Uᵀ * U = 1 from hU)
  let u : unitary (Mat N) := ⟨U, Unitary.mem_iff.mpr ⟨hu, mul_eq_one_comm.mp hu⟩⟩
  refine ⟨u, ?_⟩
  change ‖U - X‖ ≤ ‖Xᵀ * X - 1‖
  rw [norm_sub_rev U X]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Dove.frobenius_norm_sq_eq_dim_mul_sqNorm]
  exact mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)

/-- The Gram defect of a compression is the compressed ambient defect
minus the Gram matrix of the part lost across the corner. -/
theorem compressed_gram (c : GraphCorner.Coordinates P) (A : Mat N) :
    c.extend ((c.compress A)ᵀ * c.compress A - 1) =
      P * (Aᵀ * A - 1) * P - ((1 - P) * A * P)ᵀ * ((1 - P) * A * P) := by
  have hP := range_projection c
  have hQ := Capacity.Edge.complement_projection P hP
  rw [c.extend_sub, c.extend_mul, c.extend_transpose, c.extend_compress, c.extend_one]
  simp only [transpose_mul, hP.1, hQ.1]
  calc
    _ = P * Aᵀ * (P * P) * A * P - P := by noncomm_ring
    _ = P * Aᵀ * P * A * P - P * P := by rw [hP.2]
    _ = P * (Aᵀ * A - 1) * P - P * Aᵀ * (1 - P) * A * P := by noncomm_ring
    _ = P * (Aᵀ * A - 1) * P - P * Aᵀ * ((1 - P) * (1 - P)) * A * P := by rw [hQ.2]
    _ = _ := by noncomm_ring

/-- An exact unitary has only the off-corner part of the compressed Gram defect. -/
theorem unitary_corner_gram (c : GraphCorner.Coordinates P) (U : unitary (Mat N)) :
    c.extend ((c.compress (U : Mat N))ᵀ * c.compress (U : Mat N) - 1) =
      - (((1 - P) * (U : Mat N) * P)ᵀ * ((1 - P) * (U : Mat N) * P)) := by
  have hU : (U : Mat N)ᵀ * (U : Mat N) = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  rw [compressed_gram, hU, sub_self, mul_zero, zero_mul, zero_sub]

/-- Rotating a compressed contraction to an exact unitary costs its ambient
orthogonality defect plus its corner commutator. -/
theorem exists_rounded_unitary_of_defect (c : GraphCorner.Coordinates P)
    (A : Mat N) (hA : Contraction A) :
    ∃ U : unitary (Mat c.dim),
      ‖c.extend (U : Mat c.dim) - P * A * P‖ ≤ ‖Aᵀ * A - 1‖ + ‖P * A - A * P‖ := by
  let X := c.compress A
  let L := (1 - P) * A * P
  have hP := range_projection c
  have hPc := contraction_projection hP
  have hL : Contraction L := ((contraction_complement hP).mul hA).mul hPc
  obtain ⟨U, hU⟩ := exists_unitary_rounding X
  refine ⟨U, ?_⟩
  rw [← c.extend_compress, ← c.extend_sub, Dove.frobenius_norm_extend]
  change ‖(U : Mat c.dim) - X‖ ≤ ‖Aᵀ * A - 1‖ + ‖P * A - A * P‖
  refine hU.trans ?_
  rw [← Dove.frobenius_norm_extend c (Xᵀ * X - 1)]
  change ‖c.extend ((c.compress A)ᵀ * c.compress A - 1)‖ ≤ _
  rw [compressed_gram]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (mul_right_le hPc _).trans (mul_left_le hPc _)
  · exact (mul_left_le hL.transpose L).trans (projection_letter_leakage hP A).1

/-- The exact orthogonal matrix on the corner costs at most the off-corner
leakage of the ambient unitary. -/
theorem exists_rounded_unitary (c : GraphCorner.Coordinates P) (U : unitary (Mat N)) :
    ∃ U' : unitary (Mat c.dim),
      ‖c.extend (U' : Mat c.dim) - P * (U : Mat N) * P‖ ≤ ‖P * (U : Mat N) - (U : Mat N) * P‖ := by
  have hU : (U : Mat N)ᵀ * (U : Mat N) = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  simpa only [hU, sub_self, norm_zero, zero_add] using
    (exists_rounded_unitary_of_defect c (U : Mat N) (unitary_contraction U))

/-- The polar defect and the involution defect control rounding a real
contraction to an exact sign. -/
theorem exists_sign_rounding (X : Mat N) (hX : Contraction X) :
    ∃ B : Mat N, Bᵀ = B ∧ B * B = 1 ∧ Contraction B ∧
      ‖B - X‖ ≤ ‖X * X - 1‖ + 3 * ‖Xᵀ * X - 1‖ := by
  obtain ⟨U, hU⟩ := exists_unitary_rounding X
  let A : Mat N := U
  have ha : Aᵀ * A = 1 := by
    simpa only [A, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  obtain ⟨B, hB, hBs, hdist⟩ := Dove.exists_involution_rounding (show Dove.IsOrthogonal A from ha)
  have hBsym : Bᵀ = B := by rw [← mul_one Bᵀ, ← hBs, ← Matrix.mul_assoc,
    show Bᵀ * B = 1 from hB, one_mul]
  have hBcon := (contraction_iff B).mpr hB.isContraction
  have hdist' : ‖B - A‖ ≤ ‖A * A - 1‖ := by
    rw [norm_sub_rev B A]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Dove.frobenius_norm_sq_eq_dim_mul_sqNorm]
    exact mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)
  have hprod : ‖A * A - X * X‖ ≤ 2 * ‖A - X‖ := by
    rw [show A * A - X * X = (A - X) * X + A * (A - X) by noncomm_ring]
    calc
      _ ≤ ‖(A - X) * X‖ + ‖A * (A - X)‖ := norm_add_le _ _
      _ ≤ ‖A - X‖ + ‖A - X‖ :=
        add_le_add (mul_right_le hX _) (mul_left_le (unitary_contraction U) _)
      _ = _ := by ring
  have hgram : ‖A * A - 1‖ ≤ 2 * ‖A - X‖ + ‖X * X - 1‖ := by
    calc
      _ ≤ ‖A * A - X * X‖ + ‖X * X - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hprod le_rfl
  refine ⟨B, hBsym, hBs, hBcon, ?_⟩
  have hclose : ‖B - X‖ ≤ ‖B - A‖ + ‖A - X‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  change ‖A - X‖ ≤ ‖Xᵀ * X - 1‖ at hU
  linarith

/-- An ambient sign rounds to an exact sign on the corner, with no more
than the commutator error. -/
theorem exists_rounded_sign (c : GraphCorner.Coordinates P)
    (X : Mat N) (ht : Xᵀ = X) (hX : X * X = 1) :
    ∃ B : Mat c.dim, Bᵀ = B ∧ B * B = 1 ∧ Contraction B ∧
      ‖c.extend B - P * X * P‖ ≤ ‖P * X - X * P‖ := by
  let D : Mat N := (1 / 2 : ℝ) • (1 + X)
  have hD : Capacity.Edge.IsProjection D :=
    Dove.projection_of_orthogonal_involution (show Xᵀ * X = 1 by rw [ht, hX]) hX
  obtain ⟨F, hF, herr, _⟩ := exists_rounded_projection c D hD
  let B : Mat c.dim := (2 : ℝ) • F - 1
  obtain ⟨hb, hBs, _⟩ := Dove.projection_sign hF
  have hBt : Bᵀ = B := by simp only [B, transpose_sub, transpose_smul, hF.1, transpose_one]
  refine ⟨B, hBt, hBs, (contraction_iff B).mpr hb.isContraction, ?_⟩
  have hP := range_projection c
  have he : c.extend B - P * X * P = (2 : ℝ) • (c.extend F - P * D * P) := by
    have hsmul : c.extend ((2 : ℝ) • F) = (2 : ℝ) • c.extend F := by
      simp only [GraphCorner.Coordinates.extend, Matrix.mul_smul, Matrix.smul_mul]
    rw [show B = (2 : ℝ) • F - 1 from rfl, c.extend_sub, c.extend_one, hsmul]
    simp only [D, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hP.2, smul_sub, smul_add, smul_smul]
    module
  have hcomm : P * D - D * P = (1 / 2 : ℝ) • (P * X - X * P) := by
    simp only [D, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_add]
    abel
  rw [hcomm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at herr
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

end Networks.MatrixCompress
