import Capacity.Mixing

/-! The normalized trace of the signed objective on the repeated register blocks. -/

namespace Capacity.RegisterScore

open Matrix Edge Register Mixing

noncomputable section

variable {I A K J : Type*}
variable [Fintype I] [Fintype A] [Fintype K] [Fintype J]
variable [DecidableEq I] [DecidableEq A] [DecidableEq K]

local notation "Idx" => I × A × K
local notation "Mat" => Matrix (I × A × K) (I × A × K) ℝ

omit [DecidableEq K] in
private theorem register_mul_apply_left (D : I → I → Matrix K K ℝ) (M : Mat)
    (i : I) (a : A) (x : K) (q : Idx) :
    (registerMatrix D * M : Mat) (i, a, x) q = ∑ z : K, D i i x z * M (i, a, z) q := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ j : I, if i = j then
          ∑ b : A, if a = b then ∑ z : K, D i i x z * M (j, b, z) q else 0 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : i = j
      · rw [ite_eq_left hj]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : a = b <;> simp [registerMatrix, hj, hb]
      · simp [registerMatrix, hj]
    _ = _ := by simp

omit [DecidableEq K] in
theorem register_mul (D F : I → I → Matrix K K ℝ) :
    registerMatrix (A := A) D * registerMatrix F =
      registerMatrix (fun i j => D i j * F i j) := by
  ext ⟨i, a, x⟩ ⟨j, b, y⟩
  rw [register_mul_apply_left]
  by_cases h : i = j ∧ a = b
  · obtain ⟨rfl, rfl⟩ := h
    simp [registerMatrix, Matrix.mul_apply]
  · simp [registerMatrix, h]

omit [Fintype I] [Fintype A] [Fintype K] [DecidableEq K] in
theorem register_transpose (D : I → I → Matrix K K ℝ) :
    (registerMatrix (A := A) D)ᵀ =
      registerMatrix (fun i j => (D i j)ᵀ) := by
  ext ⟨i, a, x⟩ ⟨j, b, y⟩
  by_cases h : i = j ∧ a = b
  · obtain ⟨rfl, rfl⟩ := h
    simp [registerMatrix]
  · have h' : ¬(j = i ∧ b = a) := fun he => h ⟨he.1.symm, he.2.symm⟩
    simp [registerMatrix, h, h']

omit [Fintype I] [Fintype A] [Fintype K] [DecidableEq K] in
private theorem register_congr {D F : I → I → Matrix K K ℝ} (h : ∀ i, D i i = F i i) :
    registerMatrix (A := A) D = registerMatrix F := by
  ext ⟨i, a, x⟩ ⟨j, b, y⟩
  simp only [registerMatrix, h]

omit [DecidableEq K] in
theorem register_isProjection (D : I → I → Matrix K K ℝ)
    (hD : ∀ i, Edge.IsProjection (D i i)) :
    Edge.IsProjection (registerMatrix (A := A) D) := by
  constructor
  · rw [register_transpose]
    exact register_congr fun i => (hD i).1
  · rw [register_mul]
    exact register_congr fun i => (hD i).2

omit [Fintype I] [Fintype A] [Fintype K] in
theorem register_diagonal_posContraction (a₀ : A) (D : I → I → Matrix K K ℝ)
    (hX : (registerMatrix (A := A) D).PosSemidef)
    (hXc : (1 - registerMatrix (A := A) D).PosSemidef) :
    ∀ i, (D i i).PosSemidef ∧ (1 - D i i).PosSemidef := by
  intro i
  let e : K ↪ Idx := ⟨fun x => (i, a₀, x), fun _ _ h => congrArg (Prod.snd ∘ Prod.snd) h⟩
  have he : (registerMatrix (A := A) D).submatrix e e = D i i := by
    ext x y
    change (registerMatrix (A := A) D) (i, a₀, x) (i, a₀, y) = D i i x y
    simp [registerMatrix]
  refine ⟨he ▸ hX.submatrix e, ?_⟩
  have hc : ((1 - registerMatrix (A := A) D) : Mat).submatrix e e = 1 - D i i := by
    rw [Matrix.submatrix_sub]
    change (1 : Mat).submatrix e e - (registerMatrix D).submatrix e e = _
    rw [Matrix.submatrix_one_embedding, he]
  exact hc ▸ hXc.submatrix e

omit [DecidableEq K] in
theorem trace_registerMatrix (D : I → I → Matrix K K ℝ) :
    (registerMatrix (A := A) D).trace = (Fintype.card A : ℝ) * ∑ i, (D i i).trace := by
  simp only [trace, diag_apply, Fintype.sum_prod_type, registerMatrix, and_self, ↓reduceIte,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.mul_sum]

variable [Nonempty A]

omit [DecidableEq K] in
theorem tau_registerMatrix (D : I → I → Matrix K K ℝ) :
    Edge.tau (registerMatrix (A := A) D) = (∑ i, Edge.tau (D i i)) / (Fintype.card I : ℝ) := by
  simp only [Edge.tau, trace_registerMatrix, Fintype.card_prod, Nat.cast_mul, Finset.sum_div,
    div_div]
  have hn : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_left_comm (Fintype.card I : ℝ), mul_div_mul_left _ _ hn, mul_comm (Fintype.card I : ℝ)]
  exact Finset.sum_div _ _ _

theorem tau_register_field (u : I → ℝ) (D : I → I → Matrix K K ℝ) :
    Edge.tau (registerField u * registerMatrix (A := A) D) =
      (∑ i, u i * Edge.tau (D i i)) / (Fintype.card I : ℝ) := by
  rw [registerField, register_mul, tau_registerMatrix]
  simp only [Matrix.smul_mul, one_mul, Edge.tau, trace_smul, smul_eq_mul, mul_div_assoc]

theorem tau_register_edge (f : I ≃. I) (D : I → I → Matrix K K ℝ) :
    let X : Mat := registerMatrix D
    let N : Mat := liftedCoupling f
    Edge.tau (X * N * X * Nᵀ) =
      (∑ i, (f i).casesOn 0 fun j => Edge.tau (D i i * D j j)) / (Fintype.card I : ℝ) := by
  dsimp only
  rw [show registerMatrix (A := A) D * liftedCoupling f * registerMatrix D * (liftedCoupling f)ᵀ =
      registerMatrix (A := A) D * (liftedCoupling f * registerMatrix D * (liftedCoupling f)ᵀ) by
        simp only [mul_assoc]]
  rw [liftedCoupling_sandwich, register_mul, tau_registerMatrix]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases f i <;> simp [Edge.tau]

/-- Every coupled edge of a matching contributes its site trace divided by the number of sites. -/
theorem register_objective_eq_site_score
    (a : ℝ) (u : I → ℝ) (D : I → I → Matrix K K ℝ) (f : J → I ≃. I) (positive : J → Bool) :
    Ties.objective a (registerField u) (registerMatrix (A := A) D)
      (fun j => liftedCoupling (f j)) positive =
      a + ((∑ i, u i * Edge.tau (D i i)) +
        2 * ∑ j, Ties.sign (positive j) *
          (∑ i, (f j i).casesOn 0 fun i' => Edge.tau (D i i * D i' i'))) / (Fintype.card I : ℝ) := by
  have h (j : J) := tau_register_edge (A := A) (f j) D
  dsimp only at h
  simp only [Ties.objective, tau_register_field, h, ← mul_div_assoc, ← Finset.sum_div, add_div]
  rw [← add_assoc, Finset.mul_sum]
  simp only [mul_assoc]

end

end Capacity.RegisterScore
