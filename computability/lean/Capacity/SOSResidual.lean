import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Quadratic-form error bounds for augmentation-zero group algebra residuals. -/
namespace Capacity.SOSResidual

open scoped BigOperators InnerProductSpace
noncomputable section

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form of the unnormalized generator Laplacian. -/
def energy (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (x : E) : ℝ :=
  ∑ s ∈ S, ⟪x - ρ s x, x⟫_ℝ

theorem energy_eq_laplacian (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (x : E) :
    energy ρ S x =
      ⟪(∑ s ∈ S, (LinearMap.id - (ρ s).toLinearEquiv.toLinearMap) : E →ₗ[ℝ] E) x, x⟫_ℝ := by
  rw [LinearMap.sum_apply, sum_inner]
  rfl

private theorem displacement_sq (ρ : G →* E ≃ₗᵢ[ℝ] E) (g : G) (x : E) :
    ‖x - ρ g x‖ ^ 2 = 2 * ⟪x - ρ g x, x⟫_ℝ := by
  rw [norm_sub_sq_real, (ρ g).norm_map, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm (ρ g x) x]
  ring

private theorem generator_form_nonneg (ρ : G →* E ≃ₗᵢ[ℝ] E) (g : G) (x : E) :
    0 ≤ ⟪x - ρ g x, x⟫_ℝ := by
  linarith [displacement_sq ρ g x, sq_nonneg ‖x - ρ g x‖]

theorem energy_nonneg (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (x : E) :
    0 ≤ energy ρ S x :=
  Finset.sum_nonneg fun g _ => generator_form_nonneg ρ g x

private theorem displacement_mul (ρ : G →* E ≃ₗᵢ[ℝ] E) (g h : G) (x : E) :
    ‖x - ρ (g * h) x‖ ≤ ‖x - ρ g x‖ + ‖x - ρ h x‖ := by
  rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  have hsplit : x - ρ g (ρ h x) = (x - ρ g x) + ρ g (x - ρ h x) := by
    rw [map_sub]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_eq (by rw [(ρ g).norm_map])

private theorem word_displacement (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (x : E)
    (d : ℝ) (hgen : ∀ g ∈ S, ⟪x - ρ g x, x⟫_ℝ ≤ d) :
    ∀ w : List G, (∀ g ∈ w, g ∈ S) →
      ‖x - ρ w.prod x‖ ≤ (w.length : ℝ) * Real.sqrt (2 * d) := by
  intro w
  induction w with
  | nil => simp
  | cons g w ih =>
    intro hw
    have hg := hgen g (hw g (List.mem_cons_self ..))
    have hg' : ‖x - ρ g x‖ ≤ Real.sqrt (2 * d) :=
      Real.le_sqrt_of_sq_le (by rw [displacement_sq]; linarith)
    have hw' := ih (fun h hh => hw h (List.mem_cons_of_mem _ hh))
    simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (displacement_mul ρ g w.prod x).trans (by linarith)

private theorem word_form_bounds (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (x : E)
    (d : ℝ) (hd : 0 ≤ d) (hgen : ∀ g ∈ S, ⟪x - ρ g x, x⟫_ℝ ≤ d)
    (w : List G) (hw : ∀ g ∈ w, g ∈ S) (hlen : w.length ≤ 4) :
    0 ≤ ⟪x - ρ w.prod x, x⟫_ℝ ∧ ⟪x - ρ w.prod x, x⟫_ℝ ≤ 16 * d := by
  refine ⟨generator_form_nonneg ρ w.prod x, ?_⟩
  have hsqrt := Real.sqrt_nonneg (2 * d)
  have hlen' : (w.length : ℝ) ≤ 4 := by exact_mod_cast hlen
  have hle : ‖x - ρ w.prod x‖ ≤ 4 * Real.sqrt (2 * d) :=
    (word_displacement ρ S x d hgen w hw).trans (mul_le_mul_of_nonneg_right hlen' hsqrt)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [displacement_sq, mul_pow, Real.sq_sqrt (by linarith)] at hsq
  linarith

private theorem generator_form_inv (ρ : G →* E ≃ₗᵢ[ℝ] E) (g : G) (x : E) :
    ⟪x - ρ g⁻¹ x, x⟫_ℝ = ⟪x - ρ g x, x⟫_ℝ := by
  have hn : ‖x - ρ g⁻¹ x‖ = ‖x - ρ g x‖ := by
    calc
      _ = ‖ρ g (x - ρ g⁻¹ x)‖ := ((ρ g).norm_map _).symm
      _ = _ := by
        rw [map_sub, map_inv, LinearIsometryEquiv.coe_inv, (ρ g).apply_symm_apply,
          norm_sub_rev]
  have h := displacement_sq ρ g⁻¹ x
  rw [hn, displacement_sq] at h
  linarith

private theorem generator_form_le_half_energy (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : ∀ g ∈ S, g⁻¹ ∈ S) (hpair : ∀ g ∈ S, g⁻¹ ≠ g)
    (x : E) (g : G) (hg : g ∈ S) : ⟪x - ρ g x, x⟫_ℝ ≤ energy ρ S x / 2 := by
  classical
  have hinv : g⁻¹ ∈ S.erase g := Finset.mem_erase.mpr ⟨hpair g hg, hS g hg⟩
  have hle : ⟪x - ρ g⁻¹ x, x⟫_ℝ ≤ ∑ t ∈ S.erase g, ⟪x - ρ t x, x⟫_ℝ :=
    Finset.single_le_sum (fun t _ => generator_form_nonneg ρ t x) hinv
  have hsum : (∑ t ∈ S.erase g, ⟪x - ρ t x, x⟫_ℝ) + ⟪x - ρ g x, x⟫_ℝ = energy ρ S x :=
    Finset.sum_erase_add _ _ hg
  rw [generator_form_inv] at hle
  linarith

variable {ι : Type*}

/-- Evaluation of a finite group algebra expression at the representation. Multiple
indices may label the same group element. -/
def evaluate (ρ : G →* E ≃ₗᵢ[ℝ] E) (T : Finset ι) (g : ι → G) (c : ι → ℝ)
    (x : E) : E :=
  ∑ i ∈ T, c i • ρ (g i) x

private theorem residual_lower_of_generator_form (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (T : Finset ι)
    (g : ι → G) (c : ι → ℝ)
    (hword : ∀ i ∈ T, ∃ w : List G, w.prod = g i ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
    (haug : ∑ i ∈ T, c i = 0) (x : E)
    (d : ℝ) (hd : 0 ≤ d) (hgen : ∀ g ∈ S, ⟪x - ρ g x, x⟫_ℝ ≤ d) :
    -(8 * (∑ i ∈ T, |c i|)) * d ≤ ⟪evaluate ρ T g c x, x⟫_ℝ := by
  have hterm (i : ι) (hi : i ∈ T) :
      -(|c i| * (8 * d)) ≤ c i * (⟪ρ (g i) x, x⟫_ℝ + (8 * d - ⟪x, x⟫_ℝ)) := by
    obtain ⟨w, hwg, hlen, hmem⟩ := hword i hi
    have h := word_form_bounds ρ S x d hd hgen w hmem hlen
    rw [hwg, inner_sub_left] at h
    have hcenter : |⟪ρ (g i) x, x⟫_ℝ + (8 * d - ⟪x, x⟫_ℝ)| ≤ 8 * d :=
      abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
    have hmul := mul_le_mul_of_nonneg_left hcenter (abs_nonneg (c i))
    rw [← abs_mul] at hmul
    exact (neg_le_neg hmul).trans (neg_abs_le _)
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, mul_add, Finset.sum_add_distrib,
    haug, zero_mul, add_zero] at hsum
  simpa only [evaluate, sum_inner, real_inner_smul_left, neg_mul, mul_assoc,
    mul_comm 8 (∑ i ∈ T, |c i|)] using hsum

/-- An augmentation-zero residual supported on words of length at most four costs at
most eight times its coefficient ℓ¹ norm in the unnormalized Laplacian form. -/
theorem residual_lower (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (T : Finset ι)
    (g : ι → G) (c : ι → ℝ)
    (hword : ∀ i ∈ T, ∃ w : List G, w.prod = g i ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
    (haug : ∑ i ∈ T, c i = 0) (x : E) :
    -(8 * (∑ i ∈ T, |c i|)) * energy ρ S x ≤ ⟪evaluate ρ T g c x, x⟫_ℝ := by
  refine residual_lower_of_generator_form ρ S T g c hword haug x (energy ρ S x)
    (energy_nonneg ρ S x) ?_
  intro s hs
  exact Finset.single_le_sum (fun t _ => generator_form_nonneg ρ t x) hs

/-- Distinct inverse pairs in the generating set halve the residual allowance. -/
theorem residual_lower_paired (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hpair : ∀ s ∈ S, s⁻¹ ≠ s)
    (T : Finset ι) (g : ι → G) (c : ι → ℝ)
    (hword : ∀ i ∈ T, ∃ w : List G, w.prod = g i ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
    (haug : ∑ i ∈ T, c i = 0) (x : E) :
    -(4 * (∑ i ∈ T, |c i|)) * energy ρ S x ≤ ⟪evaluate ρ T g c x, x⟫_ℝ := by
  have h := residual_lower_of_generator_form ρ S T g c hword haug x (energy ρ S x / 2)
    (div_nonneg (energy_nonneg ρ S x) (by norm_num))
    (generator_form_le_half_energy ρ S hS hpair x)
  convert h using 1
  ring

/-- A nonnegative sum of squares plus the verified residual proves the quadratic
spectral-gap inequality after subtracting the residual allowance. -/
theorem certificate_lower (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (T : Finset ι)
    (g : ι → G) (c : ι → ℝ)
    (hword : ∀ i ∈ T, ∃ w : List G, w.prod = g i ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
    (haug : ∑ i ∈ T, c i = 0) {C ε : ℝ} (hC : ∑ i ∈ T, |c i| ≤ C)
    (x : E) (Q : ℝ) {κ : Type*} (U : Finset κ) (v : κ → E)
    (hcert : Q - ε * energy ρ S x = (∑ j ∈ U, ‖v j‖ ^ 2) + ⟪evaluate ρ T g c x, x⟫_ℝ) :
    (ε - 8 * C) * energy ρ S x ≤ Q := by
  have hr := residual_lower ρ S T g c hword haug x
  have hs : 0 ≤ ∑ j ∈ U, ‖v j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hc := mul_le_mul_of_nonneg_right hC (energy_nonneg ρ S x)
  linarith only [hcert, hr, hs, hc]

end
end Capacity.SOSResidual
