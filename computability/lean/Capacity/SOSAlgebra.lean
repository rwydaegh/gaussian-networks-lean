import Capacity.SOSGap
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Evaluation of rational group algebra certificates in real orthogonal representations. -/
namespace Capacity.SOSAlgebra

open scoped BigOperators InnerProductSpace MonoidAlgebra

noncomputable section

variable {G E κ : Type*} [Group G]

/-- The rational group ring involution, sending each group basis element to its inverse. -/
def reverse (a : ℚ[G]) : ℚ[G] :=
  MonoidAlgebra.ofCoeff (a.coeff.mapDomain Inv.inv)

/-- The unnormalized Laplacian in the rational group ring. -/
def delta (S : Finset G) : ℚ[G] :=
  ∑ s ∈ S, (1 - MonoidAlgebra.single s 1)

/-- The rational certificate identity for the generator Laplacian. -/
def Certificate (S : Finset G) (ε : ℚ) (U : Finset κ)
    (q : κ → ℚ[G]) (r : ℚ[G]) : Prop :=
  delta S * delta S - MonoidAlgebra.single 1 ε * delta S =
    (∑ j ∈ U, reverse (q j) * q j) + r

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def action (ρ : G →* E ≃ₗᵢ[ℝ] E) : G →* (E →ₗ[ℝ] E) where
  toFun g := (ρ g).toLinearEquiv.toLinearMap
  map_one' := by
    ext x
    change ρ 1 x = x
    simp
  map_mul' g h := by
    ext x
    change ρ (g * h) x = ρ g (ρ h x)
    rw [map_mul]
    rfl

private def scalar : ℚ →+* (E →ₗ[ℝ] E) :=
  (algebraMap ℝ (E →ₗ[ℝ] E)).comp (Rat.castHom ℝ)

private theorem scalar_eq (a : ℚ) : scalar (E := E) a = (a : ℝ) • (1 : E →ₗ[ℝ] E) := by
  change algebraMap ℝ (E →ₗ[ℝ] E) (a : ℝ) = _
  rw [Algebra.algebraMap_eq_smul_one]

/-- The representation extended linearly and multiplicatively to the rational group ring. -/
def eval (ρ : G →* E ≃ₗᵢ[ℝ] E) : ℚ[G] →+* (E →ₗ[ℝ] E) :=
  MonoidAlgebra.liftNCRingHom scalar (action ρ) (fun a _ => Algebra.commutes (a : ℝ) _)

@[simp] theorem eval_single (ρ : G →* E ≃ₗᵢ[ℝ] E) (g : G) (a : ℚ) :
    eval ρ (MonoidAlgebra.single g a) = (a : ℝ) • (ρ g).toLinearEquiv.toLinearMap := by
  change MonoidAlgebra.liftNC scalar.toAddMonoidHom (action ρ) (MonoidAlgebra.single g a) = _
  rw [MonoidAlgebra.liftNC_single]
  change scalar a * action ρ g = _
  rw [scalar_eq, smul_mul_assoc, one_mul]
  rfl

theorem eval_apply (ρ : G →* E ≃ₗᵢ[ℝ] E) (a : ℚ[G]) (x : E) :
    eval ρ a x = SOSResidual.evaluate ρ a.coeff.support id (fun g => (a.coeff g : ℝ)) x := by
  change (a.coeff.sum (fun g c => scalar c * action ρ g) : E →ₗ[ℝ] E) x = _
  simp [Finsupp.sum, scalar_eq, SOSResidual.evaluate, LinearMap.sum_apply, action]

private theorem reverse_add (a b : ℚ[G]) : reverse (a + b) = reverse a + reverse b := by
  simp only [reverse, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, MonoidAlgebra.ofCoeff_add]

private theorem reverse_single (g : G) (a : ℚ) :
    reverse (MonoidAlgebra.single g a) = MonoidAlgebra.single g⁻¹ a := by
  simp only [reverse, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, MonoidAlgebra.ofCoeff_single]

private theorem eval_reverse_inner (ρ : G →* E ≃ₗᵢ[ℝ] E) (a : ℚ[G]) (x y : E) :
    ⟪eval ρ (reverse a) x, y⟫_ℝ = ⟪x, eval ρ a y⟫_ℝ := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [reverse]
  | add a b ha hb =>
    simp only [reverse_add, map_add, LinearMap.add_apply, inner_add_left, inner_add_right, ha, hb]
  | single g a =>
    simp only [reverse_single, eval_single, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, real_inner_smul_left, real_inner_smul_right]
    rw [map_inv, LinearIsometryEquiv.inv_def, (ρ g).symm.inner_map_eq_flip,
      LinearIsometryEquiv.symm_symm]

theorem eval_delta (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) :
    eval ρ (delta S) = SpectralGap.laplacian ρ S := by
  simp only [delta, SpectralGap.laplacian, map_sum, map_sub, map_one, eval_single,
    Rat.cast_one, one_smul]
  rfl

/-- Evaluation of the certificate at an arbitrary vector in a real orthogonal representation. -/
theorem quadratic_sos (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (ε : ℚ)
    (U : Finset κ) (q : κ → ℚ[G]) (r : ℚ[G]) (hcert : Certificate S ε U q r) (x : E) :
    ⟪SpectralGap.laplacian ρ S (SpectralGap.laplacian ρ S x), x⟫_ℝ -
        (ε : ℝ) * ⟪SpectralGap.laplacian ρ S x, x⟫_ℝ =
      (∑ j ∈ U, ‖eval ρ (q j) x‖ ^ 2) + ⟪eval ρ r x, x⟫_ℝ := by
  have hone : (ρ (1 : G)).toLinearEquiv.toLinearMap = 1 := (action ρ).map_one
  have h := congrArg (fun a : ℚ[G] => ⟪eval ρ a x, x⟫_ℝ) hcert
  simp only [map_sub, map_mul, map_sum, map_add, eval_delta, eval_single,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, inner_add_left, inner_sub_left,
    sum_inner, hone, smul_mul_assoc, one_mul, LinearMap.smul_apply] at h
  change ⟪SpectralGap.laplacian ρ S (SpectralGap.laplacian ρ S x), x⟫_ℝ -
    ⟪(ε : ℝ) • SpectralGap.laplacian ρ S x, x⟫_ℝ =
      (∑ j ∈ U, ⟪eval ρ (reverse (q j)) (eval ρ (q j) x), x⟫_ℝ) +
        ⟪eval ρ r x, x⟫_ℝ at h
  simpa only [real_inner_smul_left, eval_reverse_inner, real_inner_self_eq_norm_sq] using h

/-- Evaluation with the rational parameter of the displacement certificate. -/
theorem evaluation_identity (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (U : Finset κ) (q : κ → ℚ[G]) (r : ℚ[G])
    (hcert : Certificate S (561 / 2000) U q r) :
    SOSGap.EvaluationIdentity ρ S r.coeff.support id (fun g => (r.coeff g : ℝ)) U
      (fun j => eval ρ (q j)) := by
  intro x
  simpa only [Rat.cast_div, Rat.cast_ofNat, eval_apply ρ r] using
    quadratic_sos ρ S _ U q r hcert x

omit [Group G] in
private theorem real_residual_norm_bound (r : ℚ[G])
    (hnorm : ∑ g ∈ r.coeff.support, |r.coeff g| ≤ (9 / 400 : ℚ)) :
    ∑ g ∈ r.coeff.support, |(r.coeff g : ℝ)| ≤ (9 / 400 : ℝ) := by
  have h : ((∑ g ∈ r.coeff.support, |r.coeff g| : ℚ) : ℝ) ≤ ((9 / 400 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hnorm
  simpa only [Rat.cast_sum, Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using h

section

open Capacity.SpectralGap

variable (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
  (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hpair : ∀ s ∈ S, s⁻¹ ≠ s)
  (U : Finset κ) (q : κ → ℚ[G]) (r : ℚ[G])
  (hcert : Certificate S (561 / 2000) U q r)
  (hword : ∀ g ∈ r.coeff.support, ∃ w : List G, w.prod = g ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
  (haug : ∑ g ∈ r.coeff.support, r.coeff g = 0)
  (hnorm : ∑ g ∈ r.coeff.support, |r.coeff g| ≤ (9 / 400 : ℚ))

include hS hpair hcert hword haug hnorm

/-- The quadratic certificate from the rational identity and rational residual checks. -/
theorem quadratic_certificate (x : E) :
    (381 / 2000 : ℝ) * ⟪laplacian ρ S x, x⟫_ℝ ≤
      ⟪laplacian ρ S (laplacian ρ S x), x⟫_ℝ := by
  refine SOSGap.quadratic_certificate ρ S hS hpair r.coeff.support id (fun g => (r.coeff g : ℝ))
    hword ?_ (real_residual_norm_bound r hnorm) U (fun j => eval ρ (q j))
    (evaluation_identity ρ S U q r hcert) x
  exact_mod_cast haug

variable [FiniteDimensional ℝ E]

/-- The displacement gap on the orthogonal complement of the common fixed space
of the generators. -/
theorem displacement_gap_on_kernel_complement (x : E) (hx : x ∈ (laplacian ρ S).kerᗮ) :
    (1 / 3 : ℝ) * ‖x‖ ^ 2 ≤ ∑ s ∈ S, ‖x - ρ s x‖ ^ 2 := by
  have h := inner_lower_of_certificate (laplacian ρ S) (laplacian_isSymmetric ρ S hS)
    (laplacian_nonneg ρ S) (381 / 2000 : ℝ)
    (quadratic_certificate ρ S hS hpair U q r hcert hword haug hnorm) x hx
  rw [sum_displacement_sq]
  linarith only [h, sq_nonneg ‖x‖]

/-- The gap from the rational identity and rational residual checks, expressed in
terms of distance to the invariant subspace of the representation. -/
theorem displacement_gap (hgen : Subgroup.closure (S : Set G) = ⊤) (x : E) :
    (1 / 3 : ℝ) * (Metric.infDist x {y : E | ∀ a : G, ρ a y = y}) ^ 2 ≤
      ∑ s ∈ S, ‖x - ρ s x‖ ^ 2 := by
  have h := displacement_gap_to_invariant_vectors ρ S hS hgen (381 / 2000 : ℝ)
    (quadratic_certificate ρ S hS hpair U q r hcert hword haug hnorm) x
  linarith only [h, sq_nonneg (Metric.infDist x {y : E | ∀ a : G, ρ a y = y})]

/-- The gap from the rational checks, restricted to the invariant complement. -/
theorem displacement_gap_on_complement (hgen : Subgroup.closure (S : Set G) = ⊤) (x : E)
    (hx : ∀ y : E, (∀ a : G, ρ a y = y) → ⟪y, x⟫_ℝ = 0) :
    (1 / 3 : ℝ) * ‖x‖ ^ 2 ≤ ∑ s ∈ S, ‖x - ρ s x‖ ^ 2 := by
  apply displacement_gap_on_kernel_complement ρ S hS hpair U q r hcert hword haug hnorm x
  refine ((laplacian ρ S).ker.mem_orthogonal x).mpr ?_
  intro y hy
  exact hx y ((mem_ker_laplacian_iff_invariant ρ S hgen y).mp hy)

end
end
end Capacity.SOSAlgebra
