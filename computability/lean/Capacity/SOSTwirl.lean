import Capacity.SOSGap
import Capacity.Twirl

/-! Transfer of the certified original-group gap to the finite repetition twirl. -/
namespace Capacity.SOSTwirl

open Capacity.SOSGap Capacity.SpectralGap
open scoped BigOperators InnerProductSpace

noncomputable section

variable {G H I A K ι κ : Type*} [Group G] [Group H]
variable [Fintype I] [Fintype A] [Fintype K]

local notation "Idx" => I × A × K
local notation "Mat" => Matrix (I × A × K) (I × A × K) ℝ

/-- The action of the original group on the repetition coordinate through its finite quotient. -/
def repetitionRepresentation (ρ : H →* Equiv.Perm A) (q : G →* H) :
    G →* Equiv.Perm Idx where
  toFun g := Twirl.repetitionPerm (ρ (q g))
  map_one' := by
    rw [map_one, map_one]
    apply Equiv.ext
    rintro ⟨i, a, k⟩
    rfl
  map_mul' g h := by
    rw [map_mul, map_mul]
    apply Equiv.ext
    rintro ⟨i, a, k⟩
    rfl

private theorem coordinates_sub {L : Type*} [Fintype L] (P Q : Matrix L L ℝ) :
    matrixCoordinates (P - Q) = matrixCoordinates P - matrixCoordinates Q := by
  ext ⟨i, j⟩
  rfl

private theorem coordinates_norm_sq {L : Type*} [Fintype L] (P : Matrix L L ℝ) :
    ‖matrixCoordinates P‖ ^ 2 = Register.frobeniusSq P := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rfl

private theorem coordinates_inner {L : Type*} [Fintype L] (P Q : Matrix L L ℝ) :
    ⟪matrixCoordinates P, matrixCoordinates Q⟫_ℝ = Twirl.frobeniusPair P Q := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, matrixCoordinates_apply,
    RCLike.inner_apply, conj_trivial, Twirl.frobeniusPair, mul_comm]

private theorem coordinates_injective {L : Type*} [Fintype L] :
    Function.Injective (matrixCoordinates (ι := L)) := by
  intro P Q h
  ext i j
  exact congrArg (fun x : Frobenius L => x (i, j)) h

private theorem conjugation_repetition (ρ : H →* Equiv.Perm A) (q : G →* H)
    (s : G) (P : Mat) :
    conjugation (repetitionRepresentation ρ q s) (matrixCoordinates P) =
      matrixCoordinates (Twirl.permute ρ (q s)⁻¹ P) := by
  ext ⟨⟨i, a, k⟩, ⟨j, b, l⟩⟩
  simp only [conjugation_apply, matrixCoordinates_apply, Twirl.permute_apply, map_inv]
  rfl

variable [Fintype H]

/-- A quadratic certificate in the original group gives the finite quotient twirl gap
when the generators' images generate the quotient. Injectivity on the generating set
preserves each generator's contribution to the energy. -/
theorem frobenius_gap_of_quadratic_certificate (ρ : H →* Equiv.Perm A) (q : G →* H)
    (S : Finset G) [DecidableEq H]
    (hq : Function.Surjective (q.comp (Subgroup.closure (S : Set G)).subtype))
    (hinj : Set.InjOn q (S : Set G))
    (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hcert : let σ := conjugation.comp (repetitionRepresentation (I := I) (K := K) ρ q)
      ∀ x, (381 / 2000 : ℝ) * ⟪laplacian σ S x, x⟫_ℝ ≤
        ⟪laplacian σ S (laplacian σ S x), x⟫_ℝ)
    (P : Mat) :
    (1 / 3 : ℝ) * Register.frobeniusSq (P - Twirl.average ρ P) ≤
      ∑ h ∈ S.image q, Register.frobeniusSq (P - Twirl.permute ρ h P) := by
  let φ : G →* Equiv.Perm Idx := repetitionRepresentation ρ q
  let X : Mat := Twirl.average ρ P
  let x : Frobenius Idx := matrixCoordinates (P - X)
  let σ : G →* Frobenius Idx ≃ₗᵢ[ℝ] Frobenius Idx := conjugation.comp φ
  have hx : x ∈ (laplacian σ S).kerᗮ := by
    apply ((laplacian σ S).ker.mem_orthogonal x).mpr
    intro y hy
    have hyS := (mem_ker_laplacian_iff σ S y).mp hy
    have hyClosure (s : G) (hs : s ∈ Subgroup.closure (S : Set G)) : σ s y = y := by
      induction hs using Subgroup.closure_induction with
      | mem g hg => exact hyS g hg
      | one => simp
      | mul g h _ _ hg hh =>
        rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hh, hg]
      | inv g _ hg =>
        rw [map_inv, LinearIsometryEquiv.coe_inv, ← hg, (σ g).symm_apply_apply, hg]
    let Q : Mat := fun i j => y (i, j)
    have hQ : matrixCoordinates Q = y := by
      ext ⟨i, j⟩
      rfl
    have hfixed (h : H) : Twirl.permute ρ h Q = Q := by
      obtain ⟨s, hs⟩ := hq h⁻¹
      apply coordinates_injective
      have hh := hyClosure s.1 s.2
      change q s.1 = h⁻¹ at hs
      change conjugation (φ s.1) y = y at hh
      rw [← hQ, conjugation_repetition ρ q s.1, hs, inv_inv] at hh
      exact hh
    rw [← hQ, real_inner_comm, coordinates_inner]
    exact Twirl.average_residual_orthogonal ρ P Q hfixed
  have hform := inner_lower_of_certificate (laplacian σ S) (laplacian_isSymmetric σ S hS)
    (laplacian_nonneg σ S) (381 / 2000 : ℝ) hcert x hx
  have h : (1 / 3 : ℝ) * ‖x‖ ^ 2 ≤ ∑ s ∈ S, ‖x - conjugation (φ s) x‖ ^ 2 := by
    change (1 / 3 : ℝ) * ‖x‖ ^ 2 ≤ ∑ s ∈ S, ‖x - σ s x‖ ^ 2
    rw [sum_displacement_sq]
    linarith only [hform, sq_nonneg ‖x‖]
  have hterm (s : G) : ‖x - conjugation (φ s) x‖ ^ 2 =
      Register.frobeniusSq (P - Twirl.permute ρ (q s) P) := by
    have hs : conjugation (φ s⁻¹) = (conjugation (φ s)).symm := by
      rw [map_inv, map_inv, LinearIsometryEquiv.inv_def]
    have hshift : ‖x - conjugation (φ s) x‖ =
        ‖x - conjugation (φ s⁻¹) x‖ := by
      rw [hs, ← (conjugation (φ s)).norm_map (x - (conjugation (φ s)).symm x),
        map_sub, LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
    rw [hshift]
    have he : conjugation (φ s⁻¹) x =
        matrixCoordinates (Twirl.permute ρ (q s) P) - matrixCoordinates X := by
      change conjugation (φ s⁻¹) (matrixCoordinates (P - X)) = _
      rw [coordinates_sub, map_sub, conjugation_repetition ρ q s⁻¹,
        conjugation_repetition ρ q s⁻¹, map_inv, inv_inv]
      rw [Twirl.permute_average]
    change ‖matrixCoordinates (P - X) - conjugation (φ s⁻¹) x‖ ^ 2 = _
    rw [he, coordinates_sub, sub_sub_sub_cancel_right, ← coordinates_sub, coordinates_norm_sq]
  change (1 / 3 : ℝ) * ‖matrixCoordinates (P - X)‖ ^ 2 ≤ _ at h
  rw [coordinates_norm_sq] at h
  simp_rw [hterm] at h
  rw [Finset.sum_image (fun _ ha _ hb hab => hinj ha hb hab)]
  exact h

/-- An evaluated certificate in the original group gives the finite quotient twirl gap.
Injectivity on the generating set preserves each generator's contribution to the energy. -/
theorem frobenius_gap_of_certificate_on_closure (ρ : H →* Equiv.Perm A) (q : G →* H)
    (S : Finset G) [DecidableEq H]
    (hq : Function.Surjective (q.comp (Subgroup.closure (S : Set G)).subtype))
    (hinj : Set.InjOn q (S : Set G))
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hpair : ∀ s ∈ S, s⁻¹ ≠ s)
    (T : Finset ι) (g : ι → G) (c : ι → ℝ)
    (hword : ∀ i ∈ T, ∃ w : List G, w.prod = g i ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
    (haug : ∑ i ∈ T, c i = 0) (hnorm : ∑ i ∈ T, |c i| ≤ (9 / 400 : ℝ))
    (U : Finset κ) (v : κ → Frobenius Idx → Frobenius Idx)
    (hcert : EvaluationIdentity (conjugation.comp (repetitionRepresentation ρ q)) S T g c U v)
    (P : Mat) :
    (1 / 3 : ℝ) * Register.frobeniusSq (P - Twirl.average ρ P) ≤
      ∑ h ∈ S.image q, Register.frobeniusSq (P - Twirl.permute ρ h P) := by
  exact frobenius_gap_of_quadratic_certificate ρ q S hq hinj hS
    (quadratic_certificate _ S hS hpair T g c hword haug hnorm U v hcert) P

/-- An evaluated certificate in the original group gives the finite quotient twirl gap.
Injectivity on the generating set preserves each generator's contribution to the energy. -/
theorem frobenius_gap_of_certificate (ρ : H →* Equiv.Perm A) (q : G →* H)
    (hq : Function.Surjective q) (S : Finset G) [DecidableEq H]
    (hinj : Set.InjOn q (S : Set G))
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hpair : ∀ s ∈ S, s⁻¹ ≠ s)
    (T : Finset ι) (g : ι → G) (c : ι → ℝ)
    (hword : ∀ i ∈ T, ∃ w : List G, w.prod = g i ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
    (haug : ∑ i ∈ T, c i = 0) (hnorm : ∑ i ∈ T, |c i| ≤ (9 / 400 : ℝ))
    (U : Finset κ) (v : κ → Frobenius Idx → Frobenius Idx)
    (hcert : EvaluationIdentity (conjugation.comp (repetitionRepresentation ρ q)) S T g c U v)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (P : Mat) :
    (1 / 3 : ℝ) * Register.frobeniusSq (P - Twirl.average ρ P) ≤
      ∑ h ∈ S.image q, Register.frobeniusSq (P - Twirl.permute ρ h P) := by
  apply frobenius_gap_of_certificate_on_closure ρ q S _ hinj hS hpair T g c hword haug hnorm U v hcert P
  intro h
  obtain ⟨s, hs⟩ := hq h
  exact ⟨⟨s, by simp [hgen]⟩, hs⟩

end
end Capacity.SOSTwirl
