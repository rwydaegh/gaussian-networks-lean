import Networks.HeatReplaceMehler

/-! Removing the constant and linear projections of a relative score. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Letters Letters.Channel
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)

private theorem linear_mem (B : E →L[ℝ] E) : MemLp B 2 γ :=
  IsGaussian.memLp_two_id.continuousLinearMap_comp B

private theorem linear_mean (B : E →L[ℝ] E) : (∫ x, B x ∂γ) = 0 := by
  rw [B.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]

theorem gaussian_linear_first (B : E →L[ℝ] E) (u v : E) :
    (∫ x, ⟪u, B x⟫ * ⟪x, v⟫ ∂γ) = ⟪u, B v⟫ := by
  have hc := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A (B.adjoint u) v)
    (show covarianceBilin γ = innerSL ℝ from covarianceBilin_stdGaussian)
  change covarianceBilin γ (B.adjoint u) v = innerSL ℝ (B.adjoint u) v at hc
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, innerSL_apply_apply] at hc
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at hc
  rw [ContinuousLinearMap.adjoint_inner_left] at hc
  rw [← hc]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    exact congrArg₂ (· * ·) (ContinuousLinearMap.adjoint_inner_left B x u).symm
      (real_inner_comm v x)

/-- First moments determine the linear score component, without any symmetry
assumption on the linear operator in standardized noise coordinates. -/
theorem regression_residual {f : E → E} {B : E →L[ℝ] E} (hf : MemLp f 2 γ)
    (hfirst : ∀ u v : E, (∫ x, ⟪u, f x⟫ * ⟪x, v⟫ ∂γ) = ⟪u, B v⟫) :
    let c := ∫ x, f x ∂γ
    let r := fun x => f x - c - B x
    MemLp r 2 γ ∧ (∫ x, r x ∂γ) = 0 ∧
      (∀ u v : E, (∫ x, ⟪u, r x⟫ * ⟪x, v⟫ ∂γ) = 0) := by
  let c := ∫ x, f x ∂γ
  let fc : E → E := fun x => f x - c
  have hfc : MemLp fc 2 γ := hf.sub (memLp_const c)
  have hc : Integrable (fun _ : E => c) γ := integrable_const _
  refine ⟨hfc.sub (linear_mem B), ?_, ?_⟩
  · change (∫ x, fc x - B x ∂γ) = 0
    rw [integral_sub (hfc.integrable (by simp)) ((linear_mem B).integrable (by simp)),
      integral_sub (hf.integrable (by simp)) hc,
      integral_const, probReal_univ, one_smul, linear_mean]
    rw [sub_zero]
    exact sub_self c
  · intro u v
    have hi {k : E → E} (hk : MemLp k 2 γ) :
        Integrable (fun x => ⟪u, k x⟫ * ⟪x, v⟫) γ :=
      (hk.const_inner u).integrable_mul (IsGaussian.memLp_two_id.inner_const v)
    have hv : (∫ x, ⟪x, v⟫ ∂γ) = 0 := by
      have h := integral_inner (𝕜 := ℝ) (show Integrable (fun x : E => x) γ from IsGaussian.integrable_id) v
      rw [integral_congr_ae (ae_of_all _ fun x => real_inner_comm v x), h,
        integral_id_stdGaussian, inner_zero_right]
    have hzero : (∫ x, ⟪u, c⟫ * ⟪x, v⟫ ∂γ) = 0 := by
      rw [integral_const_mul, hv, mul_zero]
    have hmain (x : E) : ⟪u, f x - c - B x⟫ * ⟪x, v⟫ =
        ⟪u, fc x⟫ * ⟪x, v⟫ - ⟪u, B x⟫ * ⟪x, v⟫ := by
      simp only [fc, inner_sub_right, sub_mul]
    have hsmall (x : E) : ⟪u, fc x⟫ * ⟪x, v⟫ =
        ⟪u, f x⟫ * ⟪x, v⟫ - ⟪u, c⟫ * ⟪x, v⟫ := by
      simp only [fc, inner_sub_right, sub_mul]
    change (∫ x, ⟪u, f x - c - B x⟫ * ⟪x, v⟫ ∂γ) = 0
    rw [integral_congr_ae (ae_of_all _ hmain), integral_sub (hi hfc) (hi (linear_mem B)),
      integral_congr_ae (ae_of_all _ hsmall),
      integral_sub (hi hf) (hi (memLp_const c)), hfirst, hzero,
      gaussian_linear_first, sub_zero, sub_self]

private theorem residual_pair_const {g : E → E} (hg : MemLp g 2 γ) (c : E)
    (hmean : (∫ x, g x ∂γ) = 0) :
    (∫ x, ⟪g x, c⟫ ∂γ) = 0 := by
  calc
    _ = ∫ x, ⟪c, g x⟫ ∂γ :=
      integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
    _ = _ := by rw [integral_inner (hg.integrable (by simp)), hmean, inner_zero_right]

private theorem residual_pair_linear {g : E → E} {B : E →L[ℝ] E} (hg : MemLp g 2 γ)
    (horth : ∀ u v : E, (∫ x, ⟪u, g x⟫ * ⟪x, v⟫ ∂γ) = 0) :
    (∫ x, ⟪g x, B x⟫ ∂γ) = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have he (x : E) : ⟪g x, B x⟫ = ∑ i, ⟪b i, g x⟫ * ⟪x, B.adjoint (b i)⟫ := by
    rw [← b.sum_inner_mul_inner (g x) (B x)]
    exact Finset.sum_congr rfl fun i _ => by
      exact congrArg₂ (· * ·) (real_inner_comm _ _)
        ((ContinuousLinearMap.adjoint_inner_left B x (b i)).symm.trans (real_inner_comm _ _))
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [horth, Finset.sum_const_zero]
  · exact fun i _ => (hg.const_inner (b i)).integrable_mul
      (IsGaussian.memLp_two_id.inner_const (B.adjoint (b i)))

/-- Bessel's inequality for the score, with the exact residual energy. -/
theorem regression_energy {f : E → E} {B : E →L[ℝ] E} (hf : MemLp f 2 γ)
    (hfirst : ∀ u v : E, (∫ x, ⟪u, f x⟫ * ⟪x, v⟫ ∂γ) = ⟪u, B v⟫) :
    let c := ∫ x, f x ∂γ
    let r := fun x => f x - c - B x
    (∫ x, ‖r x‖ ^ 2 ∂γ) + ‖c‖ ^ 2 + (∫ x, ‖B x‖ ^ 2 ∂γ) =
      ∫ x, ‖f x‖ ^ 2 ∂γ := by
  let c := ∫ x, f x ∂γ
  let r := fun x => f x - c - B x
  obtain ⟨hr, hmean, horth⟩ := regression_residual hf hfirst
  change (∫ x, ‖r x‖ ^ 2 ∂γ) + ‖c‖ ^ 2 + (∫ x, ‖B x‖ ^ 2 ∂γ) = _
  have hmain (x : E) : ‖f x‖ ^ 2 =
      ‖r x‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪r x, c⟫ + ‖B x‖ ^ 2 +
      2 * (⟪r x, B x⟫ + ⟪B x, c⟫) := by
    have hs : f x = (r x + c) + B x := by dsimp only [r]; abel
    conv_lhs => rw [hs]
    rw [norm_add_sq_real, norm_add_sq_real (r x), inner_add_left, real_inner_comm c (B x)]
    ring
  rw [integral_congr_ae (ae_of_all _ hmain)]
  change MemLp r 2 γ at hr
  change (∫ x, r x ∂γ) = 0 at hmean
  change ∀ u v : E, (∫ x, ⟪u, r x⟫ * ⟪x, v⟫ ∂γ) = 0 at horth
  have h1 := hr.norm.integrable_sq
  have h2 := integrable_const (μ := γ) (‖c‖ ^ 2)
  have h3 := (inner_integrable hr (memLp_const c)).const_mul 2
  have h4 := (linear_mem B).norm.integrable_sq
  have h5 := ((inner_integrable hr (linear_mem B)).add
    (inner_integrable (linear_mem B) (memLp_const c))).const_mul 2
  simp only [Pi.add_apply] at h5
  have hsum5 := integral_add (((h1.add h2).add h3).add h4) h5
  have hsum4 := integral_add ((h1.add h2).add h3) h4
  have hsum3 := integral_add (h1.add h2) h3
  simp only [Pi.add_apply] at hsum5 hsum4 hsum3
  rw [hsum5, hsum4, hsum3,
    integral_add h1 h2, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, residual_pair_const hr c hmean,
    integral_const_mul, integral_add (inner_integrable hr (linear_mem B))
      (inner_integrable (linear_mem B) (memLp_const c)),
    residual_pair_linear hr horth, residual_pair_const (linear_mem B) c (linear_mean B)]
  ring

theorem smooth_decomposition {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {f : E → E} (c : E) (M : E →L[ℝ] E) (hf : MemLp f 2 γ) :
    ∀ᵐ x ∂γ, smooth a f x =
      smooth a (fun z => f z - c - M z) x + c + M (a • x) := by
  let b := Real.sqrt (1 - a ^ 2)
  have hk : MemLp (fun p : E × E => f (a • p.1 + b • p.2)) 2 ((γ).prod γ) :=
    hf.comp_measurePreserving (Chaos.mix_stdGaussian ha ha1)
  filter_upwards [(hk.integrable (by simp)).prod_right_ae] with x hx
  have hz : Integrable (fun z : E => b • z) γ := (IsGaussian.memLp_two_id.const_smul b).integrable (by simp)
  have hi : Integrable (fun z : E => a • x + b • z) γ :=
    (integrable_const _).add hz
  have he : (∫ z, M (a • x + b • z) ∂γ) = M (a • x) := by
    rw [M.integral_comp_comm hi, integral_add (integrable_const _) hz, integral_const,
      probReal_univ, one_smul, integral_smul, integral_id_stdGaussian, smul_zero, add_zero]
  unfold smooth
  have hc : Integrable (fun _ : E => c) γ := integrable_const _
  have hx' : Integrable (fun z => f (a • x + b • z) - c) γ := hx.sub hc
  change (∫ z, f (a • x + b • z) ∂γ) =
    (∫ z, f (a • x + b • z) - c - M (a • x + b • z) ∂γ) + c + M (a • x)
  rw [integral_sub hx' (M.integrable_comp hi), integral_sub hx hc,
    integral_const, probReal_univ, one_smul, he]
  abel

end Networks.HeatReplace
