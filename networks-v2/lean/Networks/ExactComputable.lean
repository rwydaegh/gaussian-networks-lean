import Networks.ExactInverse
import Networks.Inverse

/-!
# Computability of the exact scalar relay formula

At a root of the power-split equation, the core sum capacity and the
resulting relay value have fast rational Cauchy names under the same
conditions. The forward construction uses the explicit quadratic root.
-/

noncomputable section

namespace Networks.Exact

open IsComputableReal

private theorem computable_sqrt {x : ℝ} (hx : IsComputableReal x) :
    IsComputableReal (Real.sqrt x) := by
  by_cases h : 0 < x
  · have hs : Real.exp (Real.log x / 2) ^ 2 = x := by
      rw [pow_two, ← Real.exp_add, show Real.log x / 2 + Real.log x / 2 = Real.log x by ring,
        Real.exp_log h]
    have he : Real.sqrt x = Real.exp (Real.log x / 2) := calc
      Real.sqrt x = Real.sqrt (Real.exp (Real.log x / 2) ^ 2) :=
        congrArg Real.sqrt hs.symm
      _ = Real.exp (Real.log x / 2) := Real.sqrt_sq (Real.exp_pos _).le
    rw [he]
    exact ((hx.log h).half).exp
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]
    exact zero

private theorem f_of_sqrt_computable {l u p : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hlc : IsComputableReal l) (huc : IsComputableReal u)
    (hs : IsComputableReal (Real.sqrt (1 - p))) : IsComputableReal (f l u p) := by
  unfold f
  exact ((((one.add (hlc.pow 2)).add (huc.pow 2)).add
    (((two.mul hlc).mul huc).mul hs)).log (by positivity)).half

private theorem sqrt_of_f_computable {l u p : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hlc : IsComputableReal l) (huc : IsComputableReal u)
    (hf : IsComputableReal (f l u p)) : IsComputableReal (Real.sqrt (1 - p)) := by
  have hden : 0 < 2 * l * u := by positivity
  have harg : 0 < 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p) := by positivity
  have hs := ((two.mul hf).exp.sub ((one.add (hlc.pow 2)).add (huc.pow 2))).div
    ((two.mul hlc).mul huc) hden.ne'
  unfold f at hs
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log harg, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hden.ne'] at hs
  exact hs

private theorem explicitSqrt_computable {l u G w : ℝ} (hl : 0 < l)
    (hlc : IsComputableReal l) (huc : IsComputableReal u)
    (hG : IsComputableReal G) (hw : IsComputableReal w) :
    IsComputableReal (explicitSqrt l u G w) := by
  have hr : IsComputableReal (splitRatio G w) := (two.mul (hG.sub hw)).exp
  have ho : IsComputableReal (offset l u (splitRatio G w)) :=
    (huc.mul hr).div hlc hl.ne'
  have hd : IsComputableReal (radicand l u (splitRatio G w)) :=
    (ho.pow 2).add (((one.add (hlc.pow 2)).sub
      (hr.mul ((one.add (hlc.pow 2)).add (huc.pow 2)))).div (hlc.pow 2) (pow_ne_zero _ hl.ne'))
  exact (computable_sqrt hd).sub ho

/-- Computability transfers in both directions at any root in the physical
range. The parameter `d` is the total outgoing-link rate for one copy,
written as `kd` in the paper. -/
theorem value_computable_iff {l u w d S C p : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hroot : j l p + w - f l u p = d - C)
    (hlc : IsComputableReal l) (huc : IsComputableReal u) (hw : IsComputableReal w)
    (hd : IsComputableReal d) (hS : IsComputableReal S) :
    IsComputableReal (S + f l u p) ↔ IsComputableReal C := by
  constructor
  · intro hv
    have hf : IsComputableReal (f l u p) := by
      simpa only [add_sub_cancel_left] using hv.sub hS
    have hp' : IsComputableReal p := by
      have h := one.sub ((sqrt_of_f_computable hl hu hlc huc hf).pow 2)
      rwa [Real.sq_sqrt (sub_nonneg.mpr hp.2), sub_sub_cancel] at h
    have hj : IsComputableReal (j l p) := by
      unfold j
      exact ((one.add ((hlc.pow 2).mul hp')).log
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) hp.1))).half
    have h := ((hd.sub hj).sub hw).add hf
    rwa [show d - j l p - w + f l u p = C by linarith] at h
  · intro hC
    have hs : IsComputableReal (Real.sqrt (1 - p)) := by
      rw [sqrt_eq_explicitSqrt hl hu hp hroot]
      exact explicitSqrt_computable hl hlc huc (hd.sub hC) hw
    exact hS.add (f_of_sqrt_computable hl hu hlc huc hs)

theorem D_computable {g : ℝ} (hg : IsComputableReal g) :
    IsComputableReal (D g) := by
  unfold D
  exact ((one.add (hg.pow 2)).log (by positivity)).half

/-- A branch of computable gain adds a computable rate to the relay value. -/
theorem value_add_D_computable_iff {l u w d S C p g : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hroot : j l p + w - f l u p = d - C)
    (hlc : IsComputableReal l) (huc : IsComputableReal u) (hw : IsComputableReal w)
    (hd : IsComputableReal d) (hS : IsComputableReal S) (hg : IsComputableReal g) :
    IsComputableReal (S + f l u p + D g) ↔ IsComputableReal C := by
  have h := value_computable_iff hl hu hp hroot hlc huc hw hd hS
  constructor
  · intro hv
    exact h.mp (by simpa only [add_sub_cancel_right] using hv.sub (D_computable hg))
  · intro hC
    exact (h.mpr hC).add (D_computable hg)

end Networks.Exact

#print axioms Networks.Exact.value_computable_iff
#print axioms Networks.Exact.value_add_D_computable_iff
