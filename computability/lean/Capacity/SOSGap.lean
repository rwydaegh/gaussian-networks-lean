import Capacity.SOSResidual
import Capacity.SpectralGap

/-! Spectral transfer from the evaluated sum-of-squares identity with a length-four
augmentation residual. -/
namespace Capacity.SOSGap

open Capacity.SOSResidual Capacity.SpectralGap
open scoped BigOperators InnerProductSpace

noncomputable section

variable {G E ι κ : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The evaluated identity for the certificate parameter `561 / 2000`. The summands
in `v` are the evaluated vectors of the square factors. -/
def EvaluationIdentity (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (T : Finset ι) (g : ι → G) (c : ι → ℝ) (U : Finset κ) (v : κ → E → E) : Prop :=
  ∀ x : E, ⟪laplacian ρ S (laplacian ρ S x), x⟫_ℝ -
      (561 / 2000 : ℝ) * ⟪laplacian ρ S x, x⟫_ℝ =
    (∑ j ∈ U, ‖v j x‖ ^ 2) + ⟪evaluate ρ T g c x, x⟫_ℝ

section

variable (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
  (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hpair : ∀ s ∈ S, s⁻¹ ≠ s)
  (T : Finset ι) (g : ι → G) (c : ι → ℝ)
  (hword : ∀ i ∈ T, ∃ w : List G, w.prod = g i ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
  (haug : ∑ i ∈ T, c i = 0) (hnorm : ∑ i ∈ T, |c i| ≤ (9 / 400 : ℝ))
  (U : Finset κ) (v : κ → E → E) (hcert : EvaluationIdentity ρ S T g c U v)

include hS hpair hword haug hnorm hcert

/-- An evaluated certificate with the stated residual bound excludes nonzero
Laplacian eigenvalues below `381 / 2000`. -/
theorem quadratic_certificate (x : E) :
    (381 / 2000 : ℝ) * ⟪laplacian ρ S x, x⟫_ℝ ≤
      ⟪laplacian ρ S (laplacian ρ S x), x⟫_ℝ := by
  have hr := residual_lower_paired ρ S hS hpair T g c hword haug x
  have hform : energy ρ S x = ⟪laplacian ρ S x, x⟫_ℝ := energy_eq_laplacian ρ S x
  rw [hform] at hr
  have hn := mul_le_mul_of_nonneg_right hnorm (laplacian_nonneg ρ S x)
  have hs : 0 ≤ ∑ j ∈ U, ‖v j x‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith only [hcert x, hr, hn, hs]

variable [FiniteDimensional ℝ E]

/-- The certified displacement bound on the orthogonal complement of the invariant
vectors of the original group. -/
theorem displacement_gap_on_complement
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : E)
    (hx : ∀ y : E, (∀ a : G, ρ a y = y) → ⟪y, x⟫_ℝ = 0) :
    (1 / 3 : ℝ) * ‖x‖ ^ 2 ≤ ∑ s ∈ S, ‖x - ρ s x‖ ^ 2 := by
  have hxker : x ∈ (laplacian ρ S).kerᗮ := by
    refine ((laplacian ρ S).ker.mem_orthogonal x).mpr ?_
    intro y hy
    exact hx y ((mem_ker_laplacian_iff_invariant ρ S hgen y).mp hy)
  have h := inner_lower_of_certificate (laplacian ρ S) (laplacian_isSymmetric ρ S hS)
    (laplacian_nonneg ρ S) (381 / 2000 : ℝ)
    (quadratic_certificate ρ S hS hpair T g c hword haug hnorm U v hcert) x hxker
  rw [sum_displacement_sq]
  linarith only [h, sq_nonneg ‖x‖]

/-- The certified bound for arbitrary vectors, using their distance to the invariant
subspace. -/
theorem displacement_gap
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : E) :
    (1 / 3 : ℝ) * (Metric.infDist x {y : E | ∀ a : G, ρ a y = y}) ^ 2 ≤
      ∑ s ∈ S, ‖x - ρ s x‖ ^ 2 := by
  have h := displacement_gap_to_invariant_vectors ρ S hS hgen (381 / 2000 : ℝ)
    (quadratic_certificate ρ S hS hpair T g c hword haug hnorm U v hcert) x
  linarith only [h, sq_nonneg (Metric.infDist x {y : E | ∀ a : G, ρ a y = y})]

end

/-- The game uses simultaneous row and column permutations on Frobenius coordinates.
The generator set remains in the original group, so different generators contribute
separately even when their permutation actions coincide. -/
theorem conjugation_displacement_gap {α : Type*} [Fintype α]
    (φ : G →* Equiv.Perm α) (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hpair : ∀ s ∈ S, s⁻¹ ≠ s)
    (T : Finset ι) (g : ι → G) (c : ι → ℝ)
    (hword : ∀ i ∈ T, ∃ w : List G, w.prod = g i ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
    (haug : ∑ i ∈ T, c i = 0) (hnorm : ∑ i ∈ T, |c i| ≤ (9 / 400 : ℝ))
    (U : Finset κ) (v : κ → Frobenius α → Frobenius α)
    (hcert : EvaluationIdentity (conjugation.comp φ) S T g c U v)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : Frobenius α)
    (hx : ∀ y : Frobenius α, (∀ a : G, conjugation (φ a) y = y) → ⟪y, x⟫_ℝ = 0) :
    (1 / 3 : ℝ) * ‖x‖ ^ 2 ≤ ∑ s ∈ S, ‖x - conjugation (φ s) x‖ ^ 2 :=
  displacement_gap_on_complement (conjugation.comp φ) S hS hpair T g c hword haug hnorm
    U v hcert hgen x hx

end
end Capacity.SOSGap
