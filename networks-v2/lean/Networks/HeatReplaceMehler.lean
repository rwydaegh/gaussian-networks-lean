import Letters.MehlerResidual
import Letters.Channel

/-! Second-order Gaussian smoothing in the replacement argument. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory
open Letters Letters.Channel
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

local notation "E" => Space n
local notation "γ" => stdGaussian (Space n)

theorem inner_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p => ⟪f p, g p⟫) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

def smooth (a : ℝ) (g : E → E) (x : E) :=
  ∫ z, g (a • x + Real.sqrt (1 - a ^ 2) • z) ∂γ

theorem smooth_mem {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {g : E → E} (hg : MemLp g 2 γ) :
    MemLp (smooth a g) 2 γ := by
  let G (p : E × E) := g (a • p.1 + Real.sqrt (1 - a ^ 2) • p.2)
  have hG : MemLp G 2 ((γ).prod γ) := hg.comp_measurePreserving (Chaos.mix_stdGaussian ha ha1)
  have hm : AEStronglyMeasurable (smooth a g) γ :=
    hG.aestronglyMeasurable.integral_prod_right'
  have hi := hG.norm.integrable_sq
  refine (memLp_two_iff_integrable_sq_norm hm).mpr
    (hi.integral_prod_left.mono' (hm.norm.pow 2) ?_)
  filter_upwards [hi.prod_right_ae, (hG.integrable (by simp)).prod_right_ae] with x hx hx'
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hX : MemLp (fun z => ‖G (x,z)‖) 2 γ :=
    (memLp_two_iff_integrable_sq hx'.norm.aestronglyMeasurable).mpr hx
  have hv := variance_nonneg (fun z => ‖G (x,z)‖) γ
  rw [variance_eq_sub hX] at hv
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
    (sub_nonneg.mp hv)

theorem smooth_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {X D : Ω → E} (hX : MeasurePreserving X μ γ) (hD : MemLp D 2 μ)
    {g : E → E} (hg : MemLp g 2 γ) :
    (∫ p, ⟪D p.1, g (a • X p.1 + Real.sqrt (1 - a ^ 2) • p.2)⟫ ∂μ.prod γ) =
      ∫ p, ⟪D p, smooth a g (X p)⟫ ∂μ := by
  have h : MeasurePreserving (fun p => (X p.1, p.2)) (μ.prod γ) ((γ).prod γ) :=
    hX.prod (MeasurePreserving.id γ)
  have hk : MemLp (fun p => g (a • X p.1 + Real.sqrt (1 - a ^ 2) • p.2)) 2 (μ.prod γ) :=
    hg.comp_measurePreserving ((Chaos.mix_stdGaussian ha ha1).comp h)
  rw [integral_prod _ (inner_integrable (hD.comp_fst γ) hk)]
  apply integral_congr_ae
  filter_upwards [(hk.integrable (by simp)).prod_right_ae] with x hx
  exact integral_inner hx (D x)

/-- Orthogonality to constants and linear functions gives a factor `a²`
in the L² norm, uniformly in the dimension. -/
theorem smooth_residual {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {g : E → E} (hg : MemLp g 2 γ)
    (hmean : (∫ z, g z ∂γ) = 0)
    (horth : ∀ u v : E, (∫ z, ⟪u, g z⟫ * ⟪z, v⟫ ∂γ) = 0) :
    (∫ x, ‖smooth a g x‖ ^ 2 ∂γ) ≤ a ^ 4 * (∫ x, ‖g x‖ ^ 2 ∂γ) := by
  have h := smooth_mem ha ha1 hg
  have hb := Mehler.vector_contraction h hg hmean horth ha ha1
  have he := smooth_pair ha ha1 (MeasurePreserving.id γ) h hg
  simp only [id_eq, real_inner_self_eq_norm_sq] at he
  rw [he] at hb
  let r := ∫ x, ‖smooth a g x‖ ^ 2 ∂γ
  let q := ∫ x, ‖g x‖ ^ 2 ∂γ
  have hr : 0 ≤ r := integral_nonneg fun _ => sq_nonneg _
  have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  have hu : r ≤ Real.sqrt r * (a ^ 2 * Real.sqrt q) := by
    exact (le_abs_self r).trans (hb.trans_eq (by ring))
  have hs : Real.sqrt r ≤ a ^ 2 * Real.sqrt q := by
    by_cases hz : 0 < Real.sqrt r
    · exact le_of_mul_le_mul_left ((Real.mul_self_sqrt hr).le.trans hu) hz
    · exact (le_of_not_gt hz).trans (by positivity)
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg r) hs 2
  rw [Real.sq_sqrt hr, mul_pow, Real.sq_sqrt hq, ← pow_mul] at hh
  exact hh

end Networks.HeatReplace
