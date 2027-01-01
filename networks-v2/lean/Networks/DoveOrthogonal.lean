import Capacity.Edges
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.LinearAlgebra.Isomorphisms

/-! Orthogonal lifts for the exact relation-to-projection reduction. -/

namespace Networks.Dove

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An orthogonal matrix on a finite real coordinate space. -/
def IsOrthogonal (U : Matrix ι ι ℝ) : Prop := Uᵀ * U = 1

/-- A real matrix that does not increase Euclidean norms. -/
def IsContraction (X : Matrix ι ι ℝ) : Prop := (1 - Xᵀ * X).PosSemidef

/-- Two copies of a matrix on the direct sum of its coordinate space with itself. -/
def doubleMatrix (X : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks X 0 0 X

omit [Fintype ι] [DecidableEq ι] in
private theorem star_eq_transpose (X : Matrix ι ι ℝ) : star X = Xᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

theorem IsOrthogonal.transpose {U : Matrix ι ι ℝ} (hU : IsOrthogonal U) :
    IsOrthogonal Uᵀ := by
  unfold IsOrthogonal at *
  rw [transpose_transpose]
  exact mul_eq_one_comm.mp hU

theorem IsOrthogonal.mul {U V : Matrix ι ι ℝ} (hU : IsOrthogonal U)
    (hV : IsOrthogonal V) : IsOrthogonal (U * V) := by
  unfold IsOrthogonal at *
  rw [transpose_mul, mul_assoc Vᵀ, ← mul_assoc Uᵀ, hU, one_mul, hV]

theorem isContraction_iff_norm_le_one (X : Matrix ι ι ℝ) :
    IsContraction X ↔ ‖X‖ ≤ 1 := by
  have hpos : 0 ≤ star X * X := star_mul_self_nonneg X
  have hself : IsSelfAdjoint (star X * X) := .of_nonneg hpos
  have hnorm : ‖star X * X‖ ≤ 1 ↔ star X * X ≤ 1 := by
    have h := norm_cfc_le_iff (id : ℝ → ℝ) (star X * X) zero_le_one
      (continuous_id.continuousOn) hself
    rw [cfc_id ℝ (star X * X)] at h
    rw [h, CFC.le_one_iff (R := ℝ) _ hself]
    constructor <;> intro H x hx
    · exact (Real.le_norm_self x).trans (H x hx)
    · simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (spectrum_nonneg_of_nonneg hpos hx)]
        using H x hx
  rw [← sq_le_one_iff₀ (norm_nonneg X), sq, ← CStarRing.norm_star_mul_self, hnorm,
    Matrix.le_iff, star_eq_transpose, IsContraction]

theorem IsContraction.transpose {X : Matrix ι ι ℝ} (hX : IsContraction X) :
    IsContraction Xᵀ := by
  rw [isContraction_iff_norm_le_one, ← conjTranspose_eq_transpose_of_trivial,
    l2_opNorm_conjTranspose]
  exact (isContraction_iff_norm_le_one X).mp hX

theorem IsOrthogonal.isContraction {U : Matrix ι ι ℝ} (hU : IsOrthogonal U) :
    IsContraction U := by
  unfold IsContraction
  rw [show Uᵀ * U = 1 from hU, sub_self]
  exact PosSemidef.zero

theorem isContraction_average {X Y : Matrix ι ι ℝ} (hX : IsContraction X)
    (hY : IsContraction Y) : IsContraction ((1 / 2 : ℝ) • (X + Y)) := by
  rw [isContraction_iff_norm_le_one] at *
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h := norm_add_le X Y
  linarith

theorem isContraction_symmetricPart {U : Matrix ι ι ℝ} (hU : IsOrthogonal U) :
    IsContraction ((1 / 2 : ℝ) • (U + Uᵀ)) ∧
      (((1 / 2 : ℝ) • (U + Uᵀ))ᵀ) = (1 / 2 : ℝ) • (U + Uᵀ) := by
  refine ⟨isContraction_average hU.isContraction hU.transpose.isContraction, ?_⟩
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm Uᵀ U]

private theorem half_add_self {κ : Type*} (X : Matrix κ κ ℝ) :
    (1 / 2 : ℝ) • (X + X) = X := by
  rw [← two_smul ℝ X, smul_smul]
  norm_num

/-- The sign associated to a projection is an orthogonal involution and recovers the projection. -/
theorem projection_sign {P : Matrix ι ι ℝ} (hP : Capacity.Edge.IsProjection P) :
    let U := (2 : ℝ) • P - 1
    IsOrthogonal U ∧ U * U = 1 ∧ (1 / 2 : ℝ) • (1 + U) = P := by
  let U := (2 : ℝ) • P - 1
  change IsOrthogonal U ∧ U * U = 1 ∧ (1 / 2 : ℝ) • (1 + U) = P
  have hsym : Uᵀ = U := by
    simp only [U, transpose_sub, transpose_smul, hP.1, transpose_one]
  have hsq : U * U = 1 := by
    dsimp [U]
    rw [two_smul ℝ P]
    calc
      (P + P - 1) * (P + P - 1) = 1 + (P * P - P) + (P * P - P) +
          (P * P - P) + (P * P - P) := by noncomm_ring
      _ = 1 := by simp [hP.2]
  refine ⟨show Uᵀ * U = 1 by rw [hsym, hsq], hsq, ?_⟩
  dsimp [U]
  rw [show 1 + ((2 : ℝ) • P - 1) = P + P by rw [two_smul ℝ P]; abel]
  exact half_add_self P

/-- An orthogonal involution gives a projection by taking its average with the identity. -/
theorem projection_of_orthogonal_involution {U : Matrix ι ι ℝ} (hU : IsOrthogonal U)
    (hsq : U * U = 1) : Capacity.Edge.IsProjection ((1 / 2 : ℝ) • (1 + U)) := by
  have hsym : Uᵀ = U := calc
    Uᵀ = Uᵀ * (U * U) := by rw [hsq, mul_one]
    _ = U := by rw [← mul_assoc, show Uᵀ * U = 1 from hU, one_mul]
  have hexpand : (1 + U) * (1 + U) = (2 : ℝ) • (1 + U) := by
    rw [two_smul ℝ]
    calc
      (1 + U) * (1 + U) = 1 + U + U + U * U := by noncomm_ring
      _ = (1 + U) + (1 + U) := by rw [hsq]; abel
  refine ⟨by rw [transpose_smul, transpose_add, transpose_one, hsym], ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, hexpand, smul_smul, smul_smul]
  norm_num

private theorem sqrt_transpose (A : Matrix ι ι ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← star_eq_transpose]
  exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq

private theorem sqrt_commute {A B : Matrix ι ι ℝ} (h : Commute A B) :
    Commute (CFC.sqrt A) B := by
  rw [CFC.sqrt_eq_cfc]
  exact h.cfc_nnreal _

private theorem block_diagonal_posSemidef {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (fromBlocks A 0 0 B).PosSemidef := by
  let W := fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B)
  have hW : Wᴴ * W = fromBlocks A 0 0 B := by
    simp only [W, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
      sqrt_transpose, transpose_zero, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add,
      CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  rw [← hW]
  exact posSemidef_conjTranspose_mul_self W

omit [Fintype ι] [DecidableEq ι] in
private theorem fromBlocks_sub {A B C D E F G H : Matrix ι ι ℝ} :
    fromBlocks A B C D - fromBlocks E F G H =
      fromBlocks (A - E) (B - F) (C - G) (D - H) := by
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  rfl

/-- Two orthogonal matrices average to a block diagonal contraction and its transpose. -/
theorem exists_orthogonal_average_with_transpose {X : Matrix ι ι ℝ} (hX : IsContraction X) :
    ∃ U V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, IsOrthogonal U ∧ IsOrthogonal V ∧
      (1 / 2 : ℝ) • (U + V) = fromBlocks X 0 0 Xᵀ := by
  let Z := fromBlocks 0 X Xᵀ 0
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 0 (-1)
  let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 0 1 1 0
  let S := CFC.sqrt (1 - Z * Z)
  have hZt : Zᵀ = Z := by simp [Z, fromBlocks_transpose]
  have hJt : Jᵀ = J := by simp [J, fromBlocks_transpose]
  have hJ2 : J * J = 1 := by simp [J, fromBlocks_multiply, fromBlocks_one]
  have hQ : IsOrthogonal Q := by
    simp [IsOrthogonal, Q, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_one]
  have hJZ : J * Z = -(Z * J) := by
    simp [J, Z, fromBlocks_multiply, fromBlocks_neg]
  have hZZ : (1 - Z * Z).PosSemidef := by
    rw [show 1 = fromBlocks (1 : Matrix ι ι ℝ) 0 0 1 from fromBlocks_one.symm]
    simp only [Z, fromBlocks_multiply, zero_mul, mul_zero, zero_add, add_zero,
      fromBlocks_sub, sub_zero]
    exact block_diagonal_posSemidef (by simpa [IsContraction] using hX.transpose) hX
  have hS2 : S * S = 1 - Z * Z := CFC.sqrt_mul_sqrt_self _ hZZ.nonneg
  have hSt : Sᵀ = S := sqrt_transpose _
  have hSZ : S * Z = Z * S := by
    apply (sqrt_commute (show Commute (1 - Z * Z) Z from ?_)).eq
    unfold Commute SemiconjBy
    noncomm_ring
  have hSJ : S * J = J * S := by
    apply (sqrt_commute (show Commute (1 - Z * Z) J from ?_)).eq
    unfold Commute SemiconjBy
    rw [sub_mul, mul_sub, one_mul, mul_one]
    congr 1
    calc
      (Z * Z) * J = Z * (Z * J) := mul_assoc _ _ _
      _ = Z * (-(J * Z)) := by rw [hJZ, neg_neg]
      _ = J * (Z * Z) := by rw [mul_neg, ← mul_assoc, ← neg_mul, ← hJZ]; noncomm_ring
  have hJS2 : (J * S) * (J * S) = 1 - Z * Z := by
    calc
      (J * S) * (J * S) = J * (S * J) * S := by noncomm_ring
      _ = (J * J) * (S * S) := by rw [hSJ]; noncomm_ring
      _ = 1 - Z * Z := by rw [hJ2, hS2, one_mul]
  have hJSt : (J * S)ᵀ = J * S := by rw [transpose_mul, hSt, hJt, hSJ]
  have hJScross : (J * S) * Z = -(Z * (J * S)) := by
    rw [mul_assoc, hSZ, ← mul_assoc, hJZ, neg_mul, mul_assoc]
  have hplus : IsOrthogonal (Z + J * S) := by
    unfold IsOrthogonal
    rw [transpose_add, hZt, hJSt]
    calc
      (Z + J * S) * (Z + J * S) =
          Z * Z + (J * S) * (J * S) + Z * (J * S) + (J * S) * Z := by noncomm_ring
      _ = 1 := by rw [hJS2, hJScross]; abel
  have hminus : IsOrthogonal (Z - J * S) := by
    unfold IsOrthogonal
    rw [transpose_sub, hZt, hJSt]
    calc
      (Z - J * S) * (Z - J * S) =
          Z * Z + (J * S) * (J * S) - Z * (J * S) - (J * S) * Z := by noncomm_ring
      _ = 1 := by rw [hJS2, hJScross]; abel
  refine ⟨(Z + J * S) * Q, (Z - J * S) * Q, hplus.mul hQ, hminus.mul hQ, ?_⟩
  rw [← add_mul, show Z + J * S + (Z - J * S) = Z + Z by abel,
    add_mul, half_add_self]
  simp [Z, Q, fromBlocks_multiply]

/-- A symmetric contraction is the symmetric part of an orthogonal matrix after doubling. -/
theorem exists_orthogonal_symmetric_part {X : Matrix ι ι ℝ} (hX : IsContraction X)
    (hXt : Xᵀ = X) :
    ∃ U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, IsOrthogonal U ∧
      (1 / 2 : ℝ) • (U + Uᵀ) = doubleMatrix X := by
  let S := CFC.sqrt (1 - X * X)
  let U := fromBlocks X S (-S) X
  have hSpos : (1 - X * X).PosSemidef := by simpa [IsContraction, hXt] using hX
  have hS2 : S * S = 1 - X * X := CFC.sqrt_mul_sqrt_self _ hSpos.nonneg
  have hSt : Sᵀ = S := sqrt_transpose _
  have hSX : S * X = X * S := by
    apply (sqrt_commute (show Commute (1 - X * X) X from ?_)).eq
    unfold Commute SemiconjBy
    noncomm_ring
  have hUt : Uᵀ = fromBlocks X (-S) S X := by
    simp only [U, fromBlocks_transpose, hXt, transpose_neg, hSt]
  refine ⟨U, ?_, ?_⟩
  · rw [IsOrthogonal, hUt]
    simp only [U, fromBlocks_multiply, neg_mul, mul_neg, neg_neg, hS2]
    -- Keep the squared root term intact when canceling the off-diagonal entries.
    rw [show X * S + -(S * X) = 0 by rw [hSX, add_neg_cancel],
      show S * X + -(X * S) = 0 by rw [hSX, add_neg_cancel],
      show X * X + (1 - X * X) = 1 by abel,
      show (1 - X * X) + X * X = 1 by abel, fromBlocks_one]
  · rw [hUt]
    change (1 / 2 : ℝ) • (fromBlocks X S (-S) X + fromBlocks X (-S) S X) = _
    simp only [fromBlocks_add, add_neg_cancel, neg_add_cancel, fromBlocks_smul, smul_zero,
      half_add_self, doubleMatrix]


/-- The polar factor can be chosen orthogonal, even for a singular square matrix. -/
theorem exists_orthogonal_polar (X : Matrix ι ι ℝ) :
    ∃ V : Matrix ι ι ℝ, IsOrthogonal V ∧ X = V * CFC.sqrt (Xᵀ * X) := by
  let A := CFC.sqrt (Xᵀ * X)
  let e := (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι ℝ)).symm
  let f := e A
  let g := e X
  have hpos : 0 ≤ Xᵀ * X := by
    simpa only [star_eq_transpose] using star_mul_self_nonneg X
  have hA : star A * A = star X * X := by
    rw [star_eq_transpose A, star_eq_transpose X, show Aᵀ = A from sqrt_transpose _]
    exact CFC.sqrt_mul_sqrt_self _ hpos
  have hgram : f.adjoint ∘ₗ f = g.adjoint ∘ₗ g := by
    simpa only [map_mul, map_star, LinearMap.star_eq_adjoint, Module.End.mul_eq_comp] using congrArg e hA
  have hnorm (x) : ‖f x‖ = ‖g x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [@norm_sq_eq_re_inner ℝ, @norm_sq_eq_re_inner ℝ, ← f.adjoint_inner_left,
      ← g.adjoint_inner_left]
    exact congrArg (fun T => inner ℝ (T x) x) hgram
  have hker : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.ker_rangeRestrict, LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker, ← norm_eq_zero, ← hnorm x, hx, norm_zero]
  let L := f.rangeRestrict.liftOfSurjective f.surjective_rangeRestrict ⟨g, hker⟩
  have hL (x) : L (f.rangeRestrict x) = g x :=
    LinearMap.equivOfSurjective_apply f.surjective_rangeRestrict hker
  let j : f.range →ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    { toLinearMap := L
      norm_map' := by
        intro y
        obtain ⟨x, rfl⟩ := f.surjective_rangeRestrict y
        rw [hL, ← hnorm x]
        rfl }
  let u := j.extend
  have hu : u.toLinearMap ∘ₗ f = g := by
    apply LinearMap.ext
    intro x
    change u (f x) = g x
    exact (j.extend_apply (f.rangeRestrict x)).trans (hL x)
  let V := e.symm u.toLinearMap
  have hV : e V = u.toLinearMap := e.apply_symm_apply _
  refine ⟨V, ?_, ?_⟩
  · rw [IsOrthogonal, ← star_eq_transpose]
    apply e.injective
    calc
      e (star V * V) = star (e V) * e V := by simp only [map_mul, map_star]
      _ = 1 := by rw [hV, LinearMap.star_eq_adjoint]; exact u.adjoint_comp_self'
      _ = e 1 := (map_one e).symm
  · apply e.injective
    calc
      e X = e V * e A := by rw [hV]; exact hu.symm
      _ = e (V * A) := (map_mul e V A).symm

/-- Two orthogonal matrices on the doubled coordinate space average to a doubled contraction. -/
theorem exists_orthogonal_average {X : Matrix ι ι ℝ} (hX : IsContraction X) :
    ∃ U V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, IsOrthogonal U ∧ IsOrthogonal V ∧
      (1 / 2 : ℝ) • (U + V) = doubleMatrix X := by
  obtain ⟨U, V, hU, hV, havg⟩ := exists_orthogonal_average_with_transpose hX
  obtain ⟨W, hW, hpolar⟩ := exists_orthogonal_polar X
  have hswap : W * Xᵀ * W = X := by
    conv_lhs => rw [hpolar, transpose_mul, sqrt_transpose]
    rw [mul_assoc W, mul_assoc (CFC.sqrt (Xᵀ * X)), show Wᵀ * W = 1 from hW, mul_one]
    exact hpolar.symm
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 0 W
  have hD : IsOrthogonal D := by
    simp [IsOrthogonal, D, fromBlocks_transpose, fromBlocks_multiply,
      show Wᵀ * W = 1 from hW, fromBlocks_one]
  refine ⟨D * U * D, D * V * D, (hD.mul hU).mul hD, (hD.mul hV).mul hD, ?_⟩
  rw [← add_mul, ← mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, havg]
  simp [D, doubleMatrix, fromBlocks_multiply, hswap]


/-- Polar rounding costs at most the normalized squared Frobenius defect of orthogonality. -/
theorem exists_orthogonal_rounding (X : Matrix ι ι ℝ) :
    ∃ V : Matrix ι ι ℝ, IsOrthogonal V ∧
      Capacity.Edge.sqNorm (X - V) ≤ Capacity.Edge.sqNorm (Xᵀ * X - 1) := by
  obtain ⟨V, hV, hpolar⟩ := exists_orthogonal_polar X
  let A := CFC.sqrt (Xᵀ * X)
  let B := A - 1
  let C := A * A - 1
  have hApos : A.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hAt : Aᵀ = A := sqrt_transpose _
  have hA2 : A * A = Xᵀ * X := by
    apply CFC.sqrt_mul_sqrt_self
    simpa only [star_eq_transpose] using star_mul_self_nonneg X
  have hBt : Bᵀ = B := by rw [show B = A - 1 from rfl, transpose_sub, hAt, transpose_one]
  have hCt : Cᵀ = C := by
    rw [show C = A * A - 1 from rfl, transpose_sub, transpose_mul, hAt, transpose_one]
  have hleft : (X - V)ᵀ * (X - V) = B * B := by
    have hdiff : X - V = V * B := by rw [show B = A - 1 from rfl, mul_sub, mul_one, ← hpolar]
    rw [hdiff, transpose_mul, hBt]
    calc
      (B * Vᵀ) * (V * B) = B * (Vᵀ * V) * B := by noncomm_ring
      _ = B * B := by rw [show Vᵀ * V = 1 from hV, mul_one]
  have hdiff : (C * C - B * B).PosSemidef := by
    have hsq : (A * A).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, hAt] using
        posSemidef_conjTranspose_mul_self A
    have haux : (A * A + A + A).PosSemidef := (hsq.add hApos).add hApos
    have hblock := haux.conjTranspose_mul_mul_same B
    rw [conjTranspose_eq_transpose_of_trivial, hBt] at hblock
    convert hblock using 1
    dsimp [B, C]
    noncomm_ring
  have htrace : (B * B).trace ≤ (C * C).trace := by
    have h := hdiff.trace_nonneg
    rwa [trace_sub, sub_nonneg] at h
  have hX2 : Xᵀ * X - 1 = C := by
    rw [show C = A * A - 1 from rfl, hA2]
  refine ⟨V, hV, ?_⟩
  rw [Capacity.Edge.sqNorm, Capacity.Edge.sqNorm, hleft, hX2, hCt, Capacity.Edge.tau,
    Capacity.Edge.tau]
  exact div_le_div_of_nonneg_right htrace (Nat.cast_nonneg _)


/-- The signed eigenspaces of the symmetric part round an orthogonal matrix to an involution. -/
theorem exists_involution_rounding {U : Matrix ι ι ℝ} (hU : IsOrthogonal U) :
    ∃ V : Matrix ι ι ℝ, IsOrthogonal V ∧ V * V = 1 ∧
      Capacity.Edge.sqNorm (U - V) ≤ Capacity.Edge.sqNorm (U * U - 1) := by
  let D := U + Uᵀ
  have hDt : Dᵀ = D := by rw [show D = U + Uᵀ from rfl, transpose_add, transpose_transpose, add_comm]
  have hDs : D.IsHermitian := by
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  let a := hDs.eigenvalues
  let b (i : ι) : ℝ := if 0 ≤ a i then 1 else -1
  let K := hDs.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ _ K
  let V := e (diagonal b)
  have he : D = e (diagonal a) := by simpa [e, K, a] using hDs.spectral_theorem
  have hVt : Vᵀ = V := by
    rw [← star_eq_transpose]
    simp only [V, ← map_star, star_eq_transpose (diagonal b), diagonal_transpose]
  have hV2 : V * V = 1 := by
    have h : diagonal b * diagonal b = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      by_cases hi : 0 ≤ a i <;> simp [b, hi]
    simpa only [V, map_mul, map_one] using congrArg e h
  have hDn : ‖D‖ ≤ 2 := by
    have h1 := (isContraction_iff_norm_le_one U).mp hU.isContraction
    have h2 := (isContraction_iff_norm_le_one Uᵀ).mp hU.transpose.isContraction
    exact (norm_add_le _ _).trans (by linarith)
  have hE : diagonal (fun i => 1 + 1 + a i * b i - a i * a i) |>.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    have hnorm := norm_apply_le_norm_cfc (id : ℝ → ℝ) D
      (hDs.eigenvalues_mem_spectrum_real i) continuous_id.continuousOn hDs
    rw [cfc_id ℝ D] at hnorm
    have ha : |a i| ≤ 2 := by simpa only [id_eq, Real.norm_eq_abs] using hnorm.trans hDn
    have hb : a i * b i = |a i| := by
      by_cases hi : 0 ≤ a i
      · simp [b, hi, abs_of_nonneg hi]
      · simp [b, hi, abs_of_neg (lt_of_not_ge hi)]
    have hsq : |a i| * |a i| = a i * a i := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    have hh := mul_nonneg (sub_nonneg.mpr ha) (add_nonneg zero_le_one (abs_nonneg (a i)))
    rw [hb]
    nlinarith
  have hpos : (1 + 1 + D * V - D * D).PosSemidef := by
    have hconj := hE.mul_mul_conjTranspose_same (K : Matrix ι ι ℝ)
    have hmap : e (diagonal (fun i => 1 + 1 + a i * b i - a i * a i)) =
        1 + 1 + D * V - D * D := by
      rw [show diagonal (fun i => 1 + 1 + a i * b i - a i * a i) =
          1 + 1 + diagonal a * diagonal b - diagonal a * diagonal a by
        simp only [diagonal_mul_diagonal, ← diagonal_one, diagonal_add, diagonal_sub]]
      simp only [map_sub, map_add, map_one, map_mul, ← he, V]
    rw [← hmap]
    simpa only [e, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hconj
  have hU1 : Uᵀ * U = 1 := hU
  have hU2 : U * Uᵀ = 1 := mul_eq_one_comm.mp hU1
  have hleft : ((U - V)ᵀ * (U - V)).trace = (1 + 1 - D * V).trace := by
    rw [transpose_sub, hVt]
    have hmul : (Uᵀ - V) * (U - V) = 1 + 1 - Uᵀ * V - V * U := by
      calc
        _ = Uᵀ * U + V * V - Uᵀ * V - V * U := by noncomm_ring
        _ = _ := by rw [hU1, hV2]
    rw [hmul, show D = U + Uᵀ from rfl, add_mul, trace_sub, trace_sub, trace_sub, trace_add,
      trace_mul_comm V U, trace_add (U * V) (Uᵀ * V)]
    ring
  have hright : (U * U - 1)ᵀ * (U * U - 1) = (1 + 1 + 1 + 1) - D * D := by
    rw [transpose_sub, transpose_mul, transpose_one]
    calc
      _ = Uᵀ * (Uᵀ * U) * U + 1 - Uᵀ * Uᵀ - U * U := by noncomm_ring
      _ = _ := by
        rw [show D = U + Uᵀ from rfl]
        simp only [add_mul, mul_add, hU1, hU2, mul_one]
        abel
  have htrace : (1 + 1 - D * V).trace ≤ (1 + 1 + 1 + 1 - D * D).trace := by
    apply sub_nonneg.mp
    rw [← trace_sub]
    convert hpos.trace_nonneg using 1
    congr 1
    abel
  refine ⟨V, show Vᵀ * V = 1 by rw [hVt, hV2], hV2, ?_⟩
  rw [Capacity.Edge.sqNorm, Capacity.Edge.sqNorm, Capacity.Edge.tau,
    Capacity.Edge.tau, hleft, hright]
  exact div_le_div_of_nonneg_right htrace (Nat.cast_nonneg _)

end

end Networks.Dove
