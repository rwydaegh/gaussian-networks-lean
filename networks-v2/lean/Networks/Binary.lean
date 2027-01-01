import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For the centered binary observation in sprint174/lupin/RESULT §2, dividing
the binary mutual information by ε²/2 gives the second moment of the
conditional mean in the limit. The entropy comparison therefore implies
the squared maximal-correlation bound (4).
-/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Networks

private theorem binEntropy_contDiffOn :
    ContDiffOn ℝ 2 Real.binEntropy (Ioo (0 : ℝ) 1) := by
  have hp : ContDiffOn ℝ 2 (fun p : ℝ => p) (Ioo (0 : ℝ) 1) := by fun_prop
  have hq : ContDiffOn ℝ 2 (fun p : ℝ => 1 - p) (Ioo (0 : ℝ) 1) := by fun_prop
  unfold Real.binEntropy
  simp only [Real.log_inv]
  exact (hp.mul (hp.log fun _ h => ne_of_gt h.1).neg).add
    (hq.mul (hq.log fun _ h => sub_ne_zero.mpr h.2.ne').neg)

private theorem binaryTaylor (p : ℝ) :
    taylorWithinEval Real.binEntropy 2 (Ioo (0 : ℝ) 1) (1 / 2) p =
      Real.log 2 - 2 * (p - 1 / 2) ^ 2 := by
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h₂ : ContDiffAt ℝ 2 Real.binEntropy (1 / 2) :=
    (binEntropy_contDiffOn _ hmid).contDiffAt (isOpen_Ioo.mem_nhds hmid)
  have h₁ : ContDiffAt ℝ 1 Real.binEntropy (1 / 2) := h₂.of_le (by norm_num)
  rw [show (2 : ℕ) = (0 + 1) + 1 by rfl, taylorWithinEval_succ, taylorWithinEval_succ,
    taylor_within_zero_eval]
  simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 from rfl]
  rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn h₁ hmid,
    iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn h₂ hmid]
  have hderiv1 : iteratedDeriv 1 Real.binEntropy (1 / 2) = 0 := by
    rw [iteratedDeriv_one, Real.deriv_binEntropy]
    norm_num
  have hderiv2 : iteratedDeriv 2 Real.binEntropy (1 / 2) = -4 := by
    rw [iteratedDeriv_eq_iterate, Real.deriv2_binEntropy]
    norm_num
  have hval : Real.binEntropy (1 / 2) = Real.log 2 := by
    simp [one_div]
  rw [hval, hderiv1, hderiv2]
  norm_num [smul_eq_mul]
  ring

private theorem tendsto_binaryTaylor_remainder :
    Tendsto (fun p : ℝ =>
      (Real.binEntropy p - (Real.log 2 - 2 * (p - 1 / 2) ^ 2)) / (p - 1 / 2) ^ 2)
      (𝓝 (1 / 2)) (𝓝 0) := by
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h := Real.taylor_tendsto (convex_Ioo (0 : ℝ) 1) hmid binEntropy_contDiffOn
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hmid)] at h
  simpa only [binaryTaylor] using h

/-- The probability of the positive outcome in the binary observation. -/
def binaryTilt (ε a : ℝ) : ℝ := (1 + ε * a) / 2

/-- Entropy drop in nats from uniform to a Bernoulli law with this bias. -/
def binaryTiltDeficit (ε a : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy (binaryTilt ε a)

/-- The normalized entropy drop tends to the square of the specified bias
coefficient. The puncture removes division by zero at ε = 0. -/
theorem tendsto_binaryTiltDeficit (a : ℝ) :
    Tendsto (fun ε : ℝ => binaryTiltDeficit ε a / (ε ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (a ^ 2)) := by
  have ht : Tendsto (fun ε : ℝ => binaryTilt ε a) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have hc : Continuous (fun ε : ℝ => binaryTilt ε a) := by
      unfold binaryTilt
      fun_prop
    have hz : binaryTilt 0 a = 1 / 2 := by simp [binaryTilt]
    rw [← hz]
    exact hc.continuousAt.continuousWithinAt
  have hr := tendsto_binaryTaylor_remainder.comp ht
  have hlim := (tendsto_const_nhds (x := a ^ 2)).sub (hr.const_mul (a ^ 2 / 2))
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : ε ≠ 0 := hε
  by_cases ha : a = 0
  · subst a
    simp [binaryTiltDeficit, binaryTilt, one_div, Function.comp_apply]
  · have hb : binaryTilt ε a - 1 / 2 = ε * a / 2 := by unfold binaryTilt; ring
    simp only [binaryTiltDeficit, Function.comp_apply]
    rw [hb]
    field_simp [he, ha]
    ring

section Finite

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Average with respect to the given finite weights. -/
def binaryAverage (p f : α → ℝ) : ℝ := ∑ x, p x * f x

/-- For normalized weights and a centered tilt, this is the information in the
binary observation about the conditioning variable. -/
def binaryTiltInformation (p f : α → ℝ) (ε : ℝ) : ℝ :=
  binaryAverage p (binaryTiltDeficit ε ∘ f)

theorem tendsto_binaryTiltInformation (p f : α → ℝ) :
    Tendsto (fun ε : ℝ => binaryTiltInformation p f ε / (ε ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (binaryAverage p (fun x => f x ^ 2))) := by
  have h := tendsto_finsetSum (Finset.univ : Finset α)
    (fun x _ => (tendsto_binaryTiltDeficit (f x)).const_mul (p x))
  simpa only [binaryTiltInformation, binaryAverage, Function.comp_apply,
    Finset.sum_div, mul_div_assoc] using h

/-- Marginal masses of the left coordinate of a finite joint law. -/
def binaryLeftMarginal (q : α → β → ℝ) (x : α) : ℝ := ∑ y, q x y

/-- Marginal masses of the right coordinate of a finite joint law. -/
def binaryRightMarginal (q : α → β → ℝ) (y : β) : ℝ := ∑ x, q x y

/-- Conditional mean given the right coordinate. Zero-mass fibres have
conditional mean zero by the convention for division in ℝ. -/
def binaryConditionalMean (q : α → β → ℝ) (f : α → ℝ) (y : β) : ℝ :=
  binaryAverage (fun x => q x y) f / binaryRightMarginal q y

private theorem binaryAverage_tilt (p f : α → ℝ) (ε : ℝ) :
    binaryAverage p (fun x => binaryTilt ε (f x)) =
      ((∑ x, p x) + ε * binaryAverage p f) / 2 := by
  unfold binaryAverage binaryTilt
  simp_rw [← mul_div_assoc, mul_add, mul_one, mul_left_comm _ ε _,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]

/-- A centered tilt under normalized weights has a uniform binary marginal,
so the weighted entropy deficit equals marginal minus conditional entropy. -/
theorem binaryTiltInformation_eq_entropy_sub (p f : α → ℝ) (ε : ℝ)
    (htotal : ∑ x, p x = 1) (hcentered : binaryAverage p f = 0) :
    binaryTiltInformation p f ε =
      Real.binEntropy (binaryAverage p (fun x => binaryTilt ε (f x))) -
        binaryAverage p (fun x => Real.binEntropy (binaryTilt ε (f x))) := by
  rw [binaryAverage_tilt, htotal, hcentered]
  simp only [mul_zero, add_zero, one_div, Real.binEntropy_two_inv, binaryTiltInformation,
    binaryAverage, Function.comp_apply, binaryTiltDeficit, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, htotal, one_mul]

omit [Fintype β] in
/-- Conditioning the binary observation on the right coordinate replaces the
original score by its conditional mean at each positive-mass fibre. -/
theorem binaryTilt_conditional (q : α → β → ℝ) (f : α → ℝ) (ε : ℝ) (y : β)
    (hmass : binaryRightMarginal q y ≠ 0) :
    binaryAverage (fun x => q x y) (fun x => binaryTilt ε (f x)) /
        binaryRightMarginal q y =
      binaryTilt ε (binaryConditionalMean q f y) := by
  rw [binaryAverage_tilt]
  change ((binaryRightMarginal q y + ε * binaryAverage (fun x => q x y) f) / 2) /
      binaryRightMarginal q y = _
  unfold binaryTilt binaryConditionalMean
  field_simp [hmass]

/-- Averaging the conditional score recovers the original mean, including
when some fibres have zero mass. -/
theorem binaryAverage_conditionalMean (q : α → β → ℝ) (f : α → ℝ)
    (hq : ∀ x y, 0 ≤ q x y) :
    binaryAverage (binaryRightMarginal q) (binaryConditionalMean q f) =
      binaryAverage (binaryLeftMarginal q) f := by
  unfold binaryAverage binaryConditionalMean
  simp_rw [binaryLeftMarginal, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : binaryRightMarginal q y = 0
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hq x y).mp hy
    simp [hy, hzero]
  · rw [mul_div_cancel₀ _ hy]
    rfl

/-- In a finite law, every sufficiently small tilt yields a valid binary channel. -/
theorem eventually_binaryTilt_admissible (f : α → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, ∀ x, binaryTilt ε (f x) ∈ Icc (0 : ℝ) 1 := by
  rw [Filter.eventually_all]
  intro x
  have hc : Continuous (fun ε : ℝ => binaryTilt ε (f x)) := by
    unfold binaryTilt
    fun_prop
  have hm : Ioo (0 : ℝ) 1 ∈ 𝓝 (binaryTilt 0 (f x)) := by
    apply Ioo_mem_nhds <;> norm_num [binaryTilt]
  exact ((hc.continuousAt.eventually_mem hm).mono fun _ h => ⟨h.1.le, h.2.le⟩).filter_mono
    nhdsWithin_le_nhds

/-- The finite weighted form of (4). The hypothesis is the binary-observation
entropy comparison in an optimal posterior, for each valid tilt of the
centered score. No strict positivity of the marginal masses is required. -/
theorem maximalCorrelation_of_binaryEntropy (q : α → β → ℝ) (σ : ℝ) (f : α → ℝ)
    (hcomparison : binaryAverage (binaryLeftMarginal q) f = 0 →
      ∀ ε : ℝ, (∀ x, binaryTilt ε (f x) ∈ Icc (0 : ℝ) 1) →
        binaryTiltInformation (binaryRightMarginal q) (binaryConditionalMean q f) ε ≤
          σ ^ 2 * binaryTiltInformation (binaryLeftMarginal q) f ε)
    (hcentered : binaryAverage (binaryLeftMarginal q) f = 0) :
    binaryAverage (binaryRightMarginal q) (fun y => binaryConditionalMean q f y ^ 2) ≤
      σ ^ 2 * binaryAverage (binaryLeftMarginal q) (fun x => f x ^ 2) := by
  apply le_of_tendsto_of_tendsto
    (tendsto_binaryTiltInformation (binaryRightMarginal q) (binaryConditionalMean q f))
    ((tendsto_binaryTiltInformation (binaryLeftMarginal q) f).const_mul (σ ^ 2))
  filter_upwards [eventually_binaryTilt_admissible f] with ε hε
  simpa only [mul_div_assoc] using
    (div_le_div_of_nonneg_right (hcomparison hcentered ε hε) (by positivity : 0 ≤ ε ^ 2 / 2))

end Finite

end Networks
