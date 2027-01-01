import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Spectral transfer for the unnormalized Laplacian of a real orthogonal representation. -/

namespace Capacity.SpectralGap

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

/-- The sum of one minus each generator action. -/
def laplacian (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) : E →ₗ[ℝ] E :=
  ∑ g ∈ S, (LinearMap.id - (ρ g).toLinearEquiv.toLinearMap)

theorem laplacian_apply (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (x : E) :
    laplacian ρ S x = ∑ g ∈ S, (x - ρ g x) := by
  simp [laplacian]

/-- The quadratic form of the Laplacian is half the sum of squared displacements. -/
theorem sum_displacement_sq (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (x : E) :
    (∑ g ∈ S, ‖x - ρ g x‖ ^ 2) = 2 * ⟪laplacian ρ S x, x⟫_ℝ := by
  rw [laplacian_apply, sum_inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [norm_sub_sq_real, (ρ g).norm_map, inner_sub_left, real_inner_comm x (ρ g x),
    real_inner_self_eq_norm_sq]
  ring

theorem laplacian_nonneg (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (x : E) :
    0 ≤ ⟪laplacian ρ S x, x⟫_ℝ := by
  have h : 0 ≤ ∑ g ∈ S, ‖x - ρ g x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_displacement_sq] at h
  linarith

/-- An inverse-closed set of generators gives a self-adjoint Laplacian. -/
theorem laplacian_isSymmetric (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : ∀ g ∈ S, g⁻¹ ∈ S) : (laplacian ρ S).IsSymmetric := by
  intro x y
  simp only [laplacian_apply, sum_inner, inner_sum, inner_sub_left, inner_sub_right]
  refine Finset.sum_bij (fun g _ => g⁻¹) hS ?_ ?_ ?_
  · intro a _ b _ hab
    exact inv_injective hab
  · intro b hb
    exact ⟨b⁻¹, hS b hb, inv_inv b⟩
  · intro g _
    rw [(ρ g).inner_map_eq_flip, map_inv, LinearIsometryEquiv.inv_def]

/-- The fixed vectors of the generators are exactly the kernel of the Laplacian. -/
theorem mem_ker_laplacian_iff (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (x : E) :
    x ∈ (laplacian ρ S).ker ↔ ∀ g ∈ S, ρ g x = x := by
  constructor
  · intro hx g hg
    have hsum : ∑ g ∈ S, ‖x - ρ g x‖ ^ 2 = 0 := by
      rw [sum_displacement_sq, LinearMap.mem_ker.mp hx, inner_zero_left, mul_zero]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum g hg
    have hn : ‖x - ρ g x‖ = 0 := by nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  · intro hx
    rw [LinearMap.mem_ker, laplacian_apply]
    exact Finset.sum_eq_zero fun g hg => sub_eq_zero.mpr (hx g hg).symm

/-- If the generators generate the group, the kernel consists of group-invariant vectors. -/
theorem mem_ker_laplacian_iff_invariant (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : E) :
    x ∈ (laplacian ρ S).ker ↔ ∀ g : G, ρ g x = x := by
  rw [mem_ker_laplacian_iff]
  constructor
  · intro hx g
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; trivial
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hx g hg
    | one => simp
    | mul g h _ _ hg hh =>
      rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hh, hg]
    | inv g _ hg =>
      rw [map_inv, LinearIsometryEquiv.coe_inv, ← hg, (ρ g).symm_apply_apply, hg]
  · exact fun hx g _ => hx g

variable [FiniteDimensional ℝ E]

/-- For a nonnegative self-adjoint operator, the quadratic certificate excludes positive
eigenvalues below ε. Its lower bound therefore holds on the orthogonal complement of
the kernel. -/
theorem inner_lower_of_certificate (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    (hnonneg : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (ε : ℝ)
    (hcert : ∀ x, ε * ⟪T x, x⟫_ℝ ≤ ⟪T (T x), x⟫_ℝ)
    (x : E) (hx : x ∈ T.kerᗮ) : ε * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ := by
  let b := hT.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  let μ := hT.eigenvalues (n := Module.finrank ℝ E) rfl
  have hb (i : Fin (Module.finrank ℝ E)) : T (b i) = μ i • b i :=
    hT.apply_eigenvectorBasis rfl i
  have hunit (i : Fin (Module.finrank ℝ E)) : ⟪b i, b i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow]
  have hspectrum (i : Fin (Module.finrank ℝ E)) : μ i = 0 ∨ ε ≤ μ i := by
    have hn := hnonneg (b i)
    simp only [hb, real_inner_smul_left, hunit, mul_one] at hn
    rcases eq_or_lt_of_le hn with h | h
    · exact Or.inl h.symm
    · have hε := hcert (b i)
      rw [hb, map_smul, hb] at hε
      simp only [real_inner_smul_left, hunit, mul_one] at hε
      exact Or.inr (le_of_mul_le_mul_right hε h)
  have hc (i : Fin (Module.finrank ℝ E)) : ⟪T x, b i⟫_ℝ = μ i * ⟪b i, x⟫_ℝ := by
    rw [hT x (b i), hb, real_inner_smul_right, real_inner_comm x (b i)]
  rw [← b.sum_sq_inner_right x, Finset.mul_sum, ← b.sum_inner_mul_inner (T x) x]
  apply Finset.sum_le_sum
  intro i _
  rw [hc]
  rcases hspectrum i with hzero | hgap
  · have hbi : b i ∈ T.ker := by rw [LinearMap.mem_ker, hb, hzero, zero_smul]
    have hz := (T.ker.mem_orthogonal x).mp hx (b i) hbi
    simp [hz]
  · rw [mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right hgap (sq_nonneg _)

/-- The displacement gap is twice the coefficient in the quadratic certificate.
The projection is onto the common fixed space of the generators. -/
theorem displacement_gap_of_certificate (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : ∀ g ∈ S, g⁻¹ ∈ S) (ε : ℝ)
    (hcert : ∀ x, ε * ⟪laplacian ρ S x, x⟫_ℝ ≤
      ⟪laplacian ρ S (laplacian ρ S x), x⟫_ℝ) (x : E) :
    2 * ε * ‖x - (laplacian ρ S).ker.starProjection x‖ ^ 2 ≤
      ∑ g ∈ S, ‖x - ρ g x‖ ^ 2 := by
  let T := laplacian ρ S
  let p := T.ker.starProjection x
  have hp : T p = 0 := LinearMap.mem_ker.mp (T.ker.starProjection_apply_mem x)
  have hT := laplacian_isSymmetric ρ S hS
  have h := inner_lower_of_certificate T hT (laplacian_nonneg ρ S) ε hcert
    (x - p) (T.ker.sub_starProjection_mem_orthogonal x)
  change 2 * ε * ‖x - p‖ ^ 2 ≤ _
  rw [sum_displacement_sq]
  change _ ≤ 2 * ⟪T x, x⟫_ℝ
  rw [map_sub, hp, sub_zero, inner_sub_right, hT x p, hp, inner_zero_right, sub_zero] at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- The gap expressed using distance to the group-invariant vectors. -/
theorem displacement_gap_to_invariant_vectors (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : ∀ g ∈ S, g⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (ε : ℝ)
    (hcert : ∀ x, ε * ⟪laplacian ρ S x, x⟫_ℝ ≤
      ⟪laplacian ρ S (laplacian ρ S x), x⟫_ℝ) (x : E) :
    2 * ε * (Metric.infDist x {y : E | ∀ g : G, ρ g y = y}) ^ 2 ≤
      ∑ g ∈ S, ‖x - ρ g x‖ ^ 2 := by
  have hfixed : {y : E | ∀ g : G, ρ g y = y} = (laplacian ρ S).ker := by
    ext y
    exact (mem_ker_laplacian_iff_invariant ρ S hgen y).symm
  rw [hfixed, ← (laplacian ρ S).ker.dist_starProjection_eq_infDist, dist_eq_norm]
  exact displacement_gap_of_certificate ρ S hS ε hcert x

/-- The arithmetic mean of the orbit of a vector. -/
def orbitAverage [Fintype G] (ρ : G →* E ≃ₗᵢ[ℝ] E) (x : E) : E :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, ρ g x

/-- For a finite group, the orthogonal projection onto the invariant vectors is orbit averaging. -/
theorem orbitAverage_eq_starProjection [Fintype G] (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : E) :
    orbitAverage ρ x = (laplacian ρ S).ker.starProjection x := by
  symm
  apply (laplacian ρ S).ker.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [mem_ker_laplacian_iff_invariant ρ S hgen]
    intro h
    simp only [orbitAverage, map_smul, map_sum]
    congr 1
    have hmul (g : G) : ρ h (ρ g x) = ρ (h * g) x := by
      rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    simp_rw [hmul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => ρ g x)
  · intro y hy
    have hf := (mem_ker_laplacian_iff_invariant ρ S hgen y).1 hy
    have hinner (g : G) : ⟪ρ g x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
      rw [(ρ g).inner_map_eq_flip, ← LinearIsometryEquiv.inv_def, ← map_inv, hf]
    have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [orbitAverage, inner_sub_left, real_inner_smul_left, sum_inner, hinner,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard,
      one_mul, sub_self]

section Permutation

variable {ι : Type*} [Fintype ι]

/-- Pullback by the inverse permutation on real Euclidean coordinates. -/
def permutation : Equiv.Perm ι →* EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
  map_one' := by ext v i; rfl
  map_mul' p q := by ext v i; rfl

@[simp] theorem permutation_apply (p : Equiv.Perm ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    permutation p x i = x (p.symm i) := rfl

/-- The Frobenius space of square real matrices, indexed by row-column pairs. -/
abbrev Frobenius (ι : Type*) [Fintype ι] := EuclideanSpace ℝ (ι × ι)

/-- Simultaneous row and column permutations on the Frobenius space. -/
def conjugation : Equiv.Perm ι →* Frobenius ι ≃ₗᵢ[ℝ] Frobenius ι :=
  permutation.comp
    { toFun := fun p => Equiv.prodCongr p p
      map_one' := by ext ⟨i, j⟩ <;> rfl
      map_mul' := fun p q => by ext ⟨i, j⟩ <;> rfl }

@[simp] theorem conjugation_apply (p : Equiv.Perm ι) (x : Frobenius ι) (i j : ι) :
    conjugation p x (i, j) = x (p.symm i, p.symm j) := rfl

/-- Flatten a matrix into its row-column indexed Euclidean coordinates. -/
def matrixCoordinates (M : Matrix ι ι ℝ) : Frobenius ι :=
  WithLp.toLp 2 fun ij => M ij.1 ij.2

@[simp] theorem matrixCoordinates_apply (M : Matrix ι ι ℝ) (i j : ι) :
    matrixCoordinates M (i, j) = M i j := rfl

theorem conjugation_matrixCoordinates [DecidableEq ι] (p : Equiv.Perm ι) (M : Matrix ι ι ℝ) :
    conjugation p (matrixCoordinates M) =
      matrixCoordinates (p⁻¹.permMatrix ℝ * M * (p⁻¹.permMatrix ℝ).transpose) := by
  ext ⟨i, j⟩
  rw [Matrix.transpose_permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  rfl

end Permutation

end

end Capacity.SpectralGap
