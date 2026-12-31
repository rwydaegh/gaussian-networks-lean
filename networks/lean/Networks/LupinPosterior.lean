import Networks.Binary
import Networks.Posterior
import Mathlib.Analysis.Convex.Jensen

/-! The finite public posterior decomposition in Lupin, Section 2. -/

noncomputable section

open scoped BigOperators Classical
open Finset Set

namespace Networks.LupinPosterior

open Posterior

universe u

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

private theorem marginal_sum_mul (p : α → ℝ) (g : α → β) (f : β → ℝ) :
    ∑ y, marginal g p y * f y = ∑ x, p x * f (g x) := by
  simp only [marginal, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

omit [Fintype β] in
private theorem marginal_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (g : α → β) (y : β) :
    0 ≤ marginal g p y := by
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hp x]

private theorem marginal_sum (p : α → ℝ) (g : α → β) :
    ∑ y, marginal g p y = ∑ x, p x := by
  simpa using marginal_sum_mul p g (fun _ => 1)

omit [Fintype β] in
private theorem eq_zero_of_marginal_eq_zero {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    {g : α → β} {y : β} (hy : marginal g p y = 0) {x : α} (hx : g x = y) :
    p x = 0 := by
  have hn : ∀ x ∈ (Finset.univ : Finset α), 0 ≤ if g x = y then p x else 0 :=
    fun x _ => by split <;> simp [hp x]
  have h := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hy x (mem_univ x)
  simpa [hx] using h

/-- Grouping finite weights by a pair of finite observations. -/
def joint (p : α → ℝ) (g : α → β) (h : α → γ) (y : β) (z : γ) : ℝ :=
  marginal (fun x => (g x, h x)) p (y, z)

omit [Fintype β] in
private theorem left_joint (p : α → ℝ) (g : α → β) (h : α → γ) :
    binaryLeftMarginal (joint p g h) = marginal g p := by
  funext y
  unfold binaryLeftMarginal joint marginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g x = y
  · simp [hx]
  · simp [hx]

omit [Fintype γ] in
private theorem right_joint (p : α → ℝ) (g : α → β) (h : α → γ) :
    binaryRightMarginal (joint p g h) = marginal h p := by
  funext z
  unfold binaryRightMarginal joint marginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : h x = z
  · simp [hx]
  · simp [hx]

private def scoreGiven (p : α → ℝ) (g : α → β) (f : α → ℝ) (y : β) : ℝ :=
  marginal g (fun x => p x * f x) y / marginal g p y

omit [Fintype γ] in
private theorem scoreGiven_joint (p : α → ℝ) (g : α → β) (h : α → γ) (f : β → ℝ) :
    scoreGiven p h (f ∘ g) = binaryConditionalMean (joint p g h) f := by
  funext z
  simp only [scoreGiven, binaryConditionalMean, right_joint, binaryAverage, joint]
  congr 1
  unfold marginal
  simp only [Function.comp_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : h x = z
  · simp [hx]
  · simp [hx]

omit [Fintype β] in
private theorem scoreGiven_comp {p : α → ℝ} {g : α → β} (f : β → ℝ) {y : β}
    (hy : marginal g p y ≠ 0) :
    scoreGiven p g (f ∘ g) y = f y := by
  unfold scoreGiven
  rw [div_eq_iff hy]
  simp only [marginal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g x = y <;> simp [hx, mul_comm]

omit [Fintype β] in
private theorem marginal_tilt {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (g : α → β) (f : α → ℝ) (ε : ℝ) (y : β) :
    marginal g (fun x => p x * (1 + ε * f x)) y =
      marginal g p y * (1 + ε * scoreGiven p g f y) := by
  have hsplit : marginal g (fun x => p x * (1 + ε * f x)) y =
      marginal g p y + ε * marginal g (fun x => p x * f x) y := by
    unfold marginal
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = y
    · simp [hx]; ring
    · simp [hx]
  rw [hsplit]
  by_cases hy : marginal g p y = 0
  · have hs : marginal g (fun x => p x * f x) y = 0 := by
      unfold marginal
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : g x = y
      · simp [hx, eq_zero_of_marginal_eq_zero hp hy hx]
      · simp [hx]
    simp [hy, hs]
  · unfold scoreGiven
    field_simp [hy]

private def entropyDrop (p q₀ q₁ : α → ℝ) : ℝ :=
  entropy p - (entropy q₀ + entropy q₁) / 2

private theorem negMulLog_tilt (p a ε : ℝ) :
    Real.negMulLog p -
      (Real.negMulLog (p * (1 + -ε * a)) + Real.negMulLog (p * (1 + ε * a))) / 2 =
        p * binaryTiltDeficit ε a := by
  have h₀ : 1 + -ε * a = 2 * (1 - binaryTilt ε a) := by unfold binaryTilt; ring
  have h₁ : 1 + ε * a = 2 * binaryTilt ε a := by unfold binaryTilt; ring
  rw [h₀, h₁]
  simp only [Real.negMulLog_mul, binaryTiltDeficit,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [show Real.negMulLog 2 = -2 * Real.log 2 by rfl]
  ring

private theorem entropyDrop_marginal (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (g : α → β) (f : α → ℝ) (ε : ℝ) :
    entropyDrop (marginal g p)
      (marginal g (fun x => p x * (1 + -ε * f x)))
      (marginal g (fun x => p x * (1 + ε * f x))) =
      binaryTiltInformation (marginal g p) (scoreGiven p g f) ε := by
  simp only [entropyDrop, entropy, marginal_tilt hp, binaryTiltInformation,
    binaryAverage, Function.comp_apply, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => negMulLog_tilt _ _ _

private theorem entropyDrop_tilt (p f : α → ℝ) (ε : ℝ) :
    entropyDrop p (fun x => p x * (1 + -ε * f x)) (fun x => p x * (1 + ε * f x)) =
      binaryTiltInformation p f ε := by
  simp only [entropyDrop, entropy, binaryTiltInformation, binaryAverage,
    Function.comp_apply, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => negMulLog_tilt _ _ _

private theorem entropyDrop_marginal_nonneg (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (g : α → β) (f : α → ℝ) (ε : ℝ) :
    0 ≤ entropyDrop (marginal g p)
      (marginal g (fun x => p x * (1 + -ε * f x)))
      (marginal g (fun x => p x * (1 + ε * f x))) := by
  rw [entropyDrop_marginal p hp]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (marginal_nonneg hp g y)
    (sub_nonneg.mpr Real.binEntropy_le_log_two)

private theorem entropyDrop_marginal_comp (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (g : α → β) (f : β → ℝ) (ε : ℝ) :
    entropyDrop (marginal g p)
      (marginal g (fun x => p x * (1 + -ε * f (g x))))
      (marginal g (fun x => p x * (1 + ε * f (g x)))) =
      entropyDrop p
        (fun x => p x * (1 + -ε * f (g x))) (fun x => p x * (1 + ε * f (g x))) := by
  change entropyDrop _
    (marginal g (fun x => p x * (1 + -ε * (f ∘ g) x)))
    (marginal g (fun x => p x * (1 + ε * (f ∘ g) x))) =
      entropyDrop p (fun x => p x * (1 + -ε * (f ∘ g) x)) (fun x => p x * (1 + ε * (f ∘ g) x))
  rw [entropyDrop_marginal p hp g (f ∘ g) ε, entropyDrop_tilt p (f ∘ g) ε]
  unfold binaryTiltInformation binaryAverage
  simp only [Function.comp_apply]
  rw [← marginal_sum_mul p g (fun y => binaryTiltDeficit ε (f y))]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : marginal g p y = 0
  · simp [hy]
  · simp [scoreGiven_comp f hy]

omit [Fintype γ] in
private theorem marginal_comp (p : α → ℝ) (g : α → β) (h : β → γ) :
    marginal h (marginal g p) = marginal (h ∘ g) p := by
  funext z
  change (∑ y, if h y = z then marginal g p y else 0) = _
  unfold marginal at ⊢
  simpa only [mul_ite, mul_one, mul_zero, Function.comp_apply, marginal] using
    marginal_sum_mul p g (fun y => if h y = z then 1 else 0)

private theorem entropy_marginal_of_injective (p : α → ℝ) (g : α → β)
    (hg : Function.Injective g) : entropy (marginal g p) = entropy p := by
  have he (x : α) : marginal g p (g x) = p x := by
    simp [marginal, hg.eq_iff]
  have hz (y : β) (hy : y ∉ Set.range g) : marginal g p y = 0 := by
    unfold marginal
    apply Finset.sum_eq_zero
    intro x _
    have hn : g x ≠ y := fun h => hy ⟨x, h⟩
    simp [hn]
  unfold entropy
  calc
    _ = ∑ y ∈ Finset.univ.image g, Real.negMulLog (marginal g p y) :=
      (Finset.sum_subset (Finset.subset_univ _) fun y _ hy =>
        by rw [hz y (by simpa using hy), Real.negMulLog_zero]).symm
    _ = ∑ x, Real.negMulLog (marginal g p (g x)) := by
      exact Finset.sum_image (fun _ _ _ _ h => hg h)
    _ = _ := by simp only [he]

private theorem entropy_cross_bound {p r : α → ℝ}
    (hp : p ∈ simplex α) (hr : r ∈ simplex α) (hs : ∀ x, r x = 0 → p x = 0) :
    entropy p ≤ ∑ x, -(p x * Real.log (r x)) := by
  have h (x : α) : Real.negMulLog (p x) ≤ -(p x * Real.log (r x)) + (r x - p x) := by
    rcases (hp.1 x).eq_or_lt with hz | hx
    · simpa only [← hz, Real.negMulLog_zero, neg_zero, zero_mul, zero_add, sub_zero]
        using hr.1 x
    have hpos := lt_of_le_of_ne (hr.1 x) (fun he => hx.ne' (hs x he.symm))
    have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpos hx)) hx.le
    rw [Real.log_div hpos.ne' hx.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at ht
    unfold Real.negMulLog
    linarith
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hr.2, hp.2, sub_self, add_zero] at ht
  exact ht

private theorem entropy_eq_cross_marginal (p : α → ℝ) (g : α → β) :
    (∑ x, -(p x * Real.log (marginal g p (g x)))) = entropy (marginal g p) := by
  simp only [entropy, Real.negMulLog, neg_mul, ← mul_neg]
  exact (marginal_sum_mul p g (fun y => -Real.log (marginal g p y))).symm

private theorem entropy_pair_submod {δ : Type*} [Fintype δ] {p : α → ℝ}
    (hp : p ∈ simplex α) (g : α → β) (h : α → γ) (k : β → δ) (l : γ → δ)
    (hkl : k ∘ g = l ∘ h) :
    entropy (marginal (fun x => (g x, h x)) p) + entropy (marginal (k ∘ g) p) ≤
      entropy (marginal g p) + entropy (marginal h p) := by
  let pg := marginal g p
  let ph := marginal h p
  let pc := marginal (k ∘ g) p
  let q := marginal (fun x => (g x, h x)) p
  let r : β × γ → ℝ := fun yz =>
    if k yz.1 = l yz.2 then pg yz.1 * ph yz.2 / pc (k yz.1) else 0
  have hpcg : marginal k pg = pc := marginal_comp p g k
  have hpch : marginal l ph = pc := (marginal_comp p h l).trans (by rw [← hkl])
  have hr₀ (y : β) : ∑ z : γ, r (y,z) = pg y := by
    have hv : (∑ z : γ, if k y = l z then ph z else 0) = pc (k y) := by
      simpa only [marginal, eq_comm (a := k y)] using congrFun hpch (k y)
    calc
      _ = pg y * (∑ z : γ, if k y = l z then ph z else 0) / pc (k y) := by
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : k y = l z <;> simp [r, hz]
      _ = pg y := by
        rw [hv]
        by_cases hy : pc (k y) = 0
        · have hz := eq_zero_of_marginal_eq_zero (marginal_nonneg hp.1 g)
            (show marginal k pg (k y) = 0 by rw [hpcg, hy]) rfl
          simp [hy, show pg y = 0 from hz]
        · exact mul_div_cancel_right₀ _ hy
  have hr : r ∈ simplex (β × γ) := by
    refine ⟨fun yz => ?_, ?_⟩
    · change 0 ≤ if k yz.1 = l yz.2 then pg yz.1 * ph yz.2 / pc (k yz.1) else 0
      split
      · exact div_nonneg (mul_nonneg (marginal_nonneg hp.1 g _) (marginal_nonneg hp.1 h _))
          (marginal_nonneg hp.1 (k ∘ g) _)
      · exact le_rfl
    · rw [Fintype.sum_prod_type, show (∑ y, ∑ z, r (y, z)) = ∑ y, pg y by simp [hr₀]]
      exact (marginal_sum p g).trans hp.2
  have hq : q ∈ simplex (β × γ) :=
    ⟨marginal_nonneg hp.1 _, (marginal_sum p _).trans hp.2⟩
  have hrpos (x : α) (hx : p x ≠ 0) :
      r (g x, h x) ≠ 0 ∧ Real.log (r (g x, h x)) =
        Real.log (pg (g x)) + Real.log (ph (h x)) - Real.log (pc (k (g x))) := by
    have hg : pg (g x) ≠ 0 :=
      fun hy => hx (eq_zero_of_marginal_eq_zero hp.1 (g := g) hy rfl)
    have hh : ph (h x) ≠ 0 :=
      fun hy => hx (eq_zero_of_marginal_eq_zero hp.1 (g := h) hy rfl)
    have hc : pc (k (g x)) ≠ 0 :=
      fun hy => hx (eq_zero_of_marginal_eq_zero hp.1 (g := k ∘ g) hy rfl)
    have hxy : k (g x) = l (h x) := congrFun hkl x
    change (if k (g x) = l (h x) then _ else 0) ≠ 0 ∧ _
    simp only [r, ite_eq_left hxy]
    exact ⟨div_ne_zero (mul_ne_zero hg hh) hc,
      (Real.log_div (mul_ne_zero hg hh) hc).trans (by rw [Real.log_mul hg hh])⟩
  have hs (yz : β × γ) (hz : r yz = 0) : q yz = 0 := by
    unfold q marginal
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxy : (g x, h x) = yz
    · rw [ite_eq_left hxy]
      exact not_not.mp fun hx => (hrpos x hx).1 (hxy.symm ▸ hz)
    · simp [hxy]
  have hG := entropy_cross_bound hq hr hs
  have hx : (∑ yz, -(q yz * Real.log (r yz))) =
      (∑ x, -(p x * Real.log (pg (g x)))) +
      (∑ x, -(p x * Real.log (ph (h x)))) -
      (∑ x, -(p x * Real.log (pc (k (g x))))) := by
    simp_rw [← mul_neg]
    rw [marginal_sum_mul p (fun x => (g x, h x)) (fun yz => -Real.log (r yz)),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hz : p x = 0
    · simp [hz]
    · rw [(hrpos x hz).2]
      ring
  rw [hx, show (∑ x, -(p x * Real.log (pg (g x)))) = entropy pg from entropy_eq_cross_marginal p g] at hG
  have hh := entropy_eq_cross_marginal p h
  have hk := entropy_eq_cross_marginal p (k ∘ g)
  change entropy q ≤ entropy pg +
      (∑ x, -(p x * Real.log (marginal h p (h x)))) -
      (∑ x, -(p x * Real.log (marginal (k ∘ g) p ((k ∘ g) x)))) at hG
  rw [hh, hk] at hG
  linarith

variable {ι : Type u} [Fintype ι] (A : ι → Type u) [∀ i, Fintype (A i)]

private abbrev Word := ∀ i, A i

/-- The total correlation of a finite law, in nats. -/
def totalCorrelation (p : Word A → ℝ) : ℝ :=
  (∑ i, entropy (marginal (fun x => x i) p)) - entropy p

/-- Conditional expectation from coordinate i to its complement has squared norm
at most σ² on centered functions. -/
def smallCorrelation (σ : ℝ) (p : Word A → ℝ) : Prop :=
  ∀ (i : ι) (f : A i → ℝ),
    binaryAverage (marginal (fun x => x i) p) f = 0 →
    binaryAverage (marginal (complement A i) p)
      (fun z => binaryConditionalMean (joint p (fun x => x i) (complement A i)) f z ^ 2) ≤
      σ ^ 2 * binaryAverage (marginal (fun x => x i) p) (fun y => f y ^ 2)

set_option maxHeartbeats 1000000 in
private theorem binaryTilt_comparison {σ : ℝ} {p : Word A → ℝ} (hp : p ∈ simplex (Word A))
    (hopt : IsMinOn Prod.snd (fiber (priced A (σ ^ 2)) p) (p, priced A (σ ^ 2) p))
    (i : ι) (f : A i → ℝ) (hcenter : binaryAverage (marginal (fun x => x i) p) f = 0)
    (ε : ℝ) (hε : ∀ x, binaryTilt ε (f x) ∈ Icc (0 : ℝ) 1) :
    binaryTiltInformation (marginal (complement A i) p)
        (binaryConditionalMean (joint p (fun x => x i) (complement A i)) f) ε ≤
      σ ^ 2 * binaryTiltInformation (marginal (fun x => x i) p) f ε := by
  classical
  let k : Word A → ℝ := fun x => f (x i)
  let q₀ : Word A → ℝ := fun x => p x * (1 + -ε * k x)
  let q₁ : Word A → ℝ := fun x => p x * (1 + ε * k x)
  have hc : ∑ x : Word A, p x * (ε * f (x i)) = 0 := by
    simp_rw [mul_left_comm _ ε]
    rw [← Finset.mul_sum, ← marginal_sum_mul p (fun x => x i) f]
    rw [show (∑ y, marginal (fun x => x i) p y * f y) = 0 from hcenter, mul_zero]
  have hb (x : A i) : |ε * f x| ≤ 1 := by
    have hh := hε x
    simp only [binaryTilt, Set.mem_Icc] at hh
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hprice := local_binary_split_priced A (σ ^ 2) hp hopt i (fun x => ε * f x) hb hc
  simp only [← neg_mul] at hprice
  change dependence A p - (dependence A q₀ + dependence A q₁) / 2 ≤
    σ ^ 2 * entropyDrop p q₀ q₁ at hprice
  let d (j : ι) : ℝ := entropyDrop (marginal (fun x => x j) p)
      (marginal (fun x => x j) q₀) (marginal (fun x => x j) q₁) +
    entropyDrop (marginal (complement A j) p) (marginal (complement A j) q₀)
      (marginal (complement A j) q₁) - entropyDrop p q₀ q₁
  have hd : (∑ j, d j) = dependence A p - (dependence A q₀ + dependence A q₁) / 2 := by
    simp only [d, entropyDrop, dependence, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div]
    ring
  have hcoord : entropyDrop (marginal (fun x => x i) p)
      (marginal (fun x => x i) q₀) (marginal (fun x => x i) q₁) = entropyDrop p q₀ q₁ :=
    entropyDrop_marginal_comp p hp.1 (fun x => x i) f ε
  have hrest : entropyDrop (marginal (complement A i) p)
      (marginal (complement A i) q₀) (marginal (complement A i) q₁) =
      binaryTiltInformation (marginal (complement A i) p)
        (binaryConditionalMean (joint p (fun x => x i) (complement A i)) f) ε := by
    have h := entropyDrop_marginal p hp.1 (complement A i) (f ∘ fun x => x i) ε
    rw [scoreGiven_joint] at h
    exact h
  have hdi : d i = binaryTiltInformation (marginal (complement A i) p)
      (binaryConditionalMean (joint p (fun x => x i) (complement A i)) f) ε := by
    simp only [d, hcoord, hrest]
    ring
  have hd0 (j : ι) : 0 ≤ d j := by
    by_cases hji : j = i
    · subst j
      dsimp only [d]
      rw [hcoord]
      have h := entropyDrop_marginal_nonneg p hp.1 (complement A i) k ε
      linarith
    · have hcomp : entropyDrop (marginal (complement A j) p)
          (marginal (complement A j) q₀) (marginal (complement A j) q₁) =
          entropyDrop p q₀ q₁ :=
        entropyDrop_marginal_comp p hp.1 (complement A j)
          (fun z => f (z ⟨i, Ne.symm hji⟩)) ε
      dsimp only [d]
      rw [hcomp]
      have h := entropyDrop_marginal_nonneg p hp.1 (fun x : Word A => x j) k ε
      linarith
  have hfull : entropyDrop p q₀ q₁ =
      binaryTiltInformation (marginal (fun x => x i) p) f ε := by
    have ht := entropyDrop_tilt p (f ∘ fun x => x i) ε
    rw [show entropyDrop p q₀ q₁ = _ from ht]
    exact (marginal_sum_mul p (fun x => x i) (binaryTiltDeficit ε ∘ f)).symm
  rw [← hdi]
  exact (Finset.single_le_sum (fun j _ => hd0 j) (Finset.mem_univ i)).trans
    (by simpa only [hd, hfull] using hprice)

/-- Any optimal posterior has small maximal correlation. -/
theorem smallCorrelation_of_optimal {σ : ℝ} {p : Word A → ℝ} (hp : p ∈ simplex (Word A))
    (hopt : IsMinOn Prod.snd (fiber (priced A (σ ^ 2)) p) (p, priced A (σ ^ 2) p)) :
    smallCorrelation A σ p := by
  intro i f hc
  let q := joint p (fun x => x i) (complement A i)
  rw [← left_joint p (fun x => x i) (complement A i)] at hc ⊢
  rw [← right_joint p (fun x => x i) (complement A i)]
  apply maximalCorrelation_of_binaryEntropy q σ f _ hc
  rw [left_joint, right_joint]
  exact binaryTilt_comparison A hp hopt i f

private def proj (s : Finset ι) (x : Word A) (j : s) : A j := x j

private def entOn (p : Word A → ℝ) (s : Finset ι) : ℝ := entropy (marginal (proj A s) p)

private theorem entropy_const_unit (p : α → ℝ) (hp : p ∈ simplex α) :
    entropy (marginal (fun _ : α => ()) p) = 0 := by
  simp [entropy, marginal, hp.2]

private theorem entropy_pair_le {p : α → ℝ} (hp : p ∈ simplex α) (g : α → β) (h : α → γ) :
    entropy (marginal (fun x => (g x, h x)) p) ≤ entropy (marginal g p) + entropy (marginal h p) := by
  simpa only [Function.comp_def, entropy_const_unit p hp, add_zero] using
    entropy_pair_submod hp g h (fun _ => ()) (fun _ => ()) rfl

private theorem entOn_empty {p : Word A → ℝ} (hp : p ∈ simplex (Word A)) :
    entOn A p ∅ = 0 := by
  let k : (∀ j : (∅ : Finset ι), A j) → Unit := fun _ => ()
  have hk : Function.Injective k := fun x y _ => funext fun j => (Finset.notMem_empty _ j.property).elim
  have he := entropy_marginal_of_injective (marginal (proj A ∅) p) k hk
  rw [marginal_comp] at he
  exact he.symm.trans (entropy_const_unit p hp)

private theorem entOn_univ (p : Word A → ℝ) : entOn A p Finset.univ = entropy p :=
  entropy_marginal_of_injective p (proj A Finset.univ)
    (fun _ _ h => funext fun j => congrFun h ⟨j, Finset.mem_univ _⟩)

private theorem complement_entropy (p : Word A → ℝ) (i : ι) :
    entropy (marginal (complement A i) p) = entOn A p (Finset.univ.erase i) := by
  let k (y : ∀ j : (Finset.univ.erase i : Finset ι), A j) (j : {j // j ≠ i}) : A j :=
    y ⟨j, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
  have hk : Function.Injective k := fun x y h => funext fun j =>
    congrFun h ⟨j, (Finset.mem_erase.mp j.2).1⟩
  have h := entropy_marginal_of_injective (marginal (proj A (Finset.univ.erase i)) p) k hk
  rw [marginal_comp] at h
  exact h

private theorem entOn_insert_upper {p : Word A → ℝ} (hp : p ∈ simplex (Word A))
    (i : ι) (s : Finset ι) :
    entOn A p (insert i s) ≤ entOn A p s + entropy (marginal (fun x => x i) p) := by
  let k (y : ∀ j : (insert i s : Finset ι), A j) :=
    ((fun j : s => y ⟨j, Finset.mem_insert_of_mem j.2⟩), y ⟨i, Finset.mem_insert_self _ _⟩)
  have hk : Function.Injective k := by
    intro x y he
    funext j
    rcases Finset.mem_insert.mp j.2 with hj | hj
    · have hje : j = ⟨i, Finset.mem_insert_self _ _⟩ := Subtype.ext hj
      rw [hje]
      exact congrArg Prod.snd he
    · exact congrFun (congrArg Prod.fst he) ⟨j, hj⟩
  have h := entropy_marginal_of_injective (marginal (proj A (insert i s)) p) k hk
  rw [marginal_comp] at h
  change entropy (marginal (proj A (insert i s)) p) ≤ _
  rw [← h]
  exact entropy_pair_le hp (proj A s) (fun x => x i)

private theorem entOn_insert_lower {p : Word A → ℝ} (hp : p ∈ simplex (Word A))
    {i : ι} {s : Finset ι} (hi : i ∉ s) :
    entropy p + entOn A p s ≤ entOn A p (insert i s) +
      entropy (marginal (complement A i) p) := by
  let g := proj A (insert i s)
  let h := complement A i
  let k (y : ∀ j : (insert i s : Finset ι), A j) (j : s) : A j :=
    y ⟨j, Finset.mem_insert_of_mem j.2⟩
  let l (y : ∀ j : {j // j ≠ i}, A j) (j : s) : A j :=
    y ⟨j, fun he => hi (he ▸ j.2)⟩
  have hinj : Function.Injective (fun x : Word A => (g x, h x)) := by
    intro x y he
    funext j
    by_cases hj : j = i
    · subst j
      exact congrFun (congrArg Prod.fst he) ⟨i, Finset.mem_insert_self _ _⟩
    · exact congrFun (congrArg Prod.snd he) ⟨j, hj⟩
  have hle := entropy_pair_submod hp g h k l (rfl : k ∘ g = l ∘ h)
  rw [entropy_marginal_of_injective p _ hinj] at hle
  exact hle

private theorem entOn_upper {p : Word A → ℝ} (hp : p ∈ simplex (Word A)) (s : Finset ι) :
    entOn A p s ≤ ∑ i ∈ s, entropy (marginal (fun x => x i) p) := by
  induction s using Finset.induction_on with
  | empty => simp [entOn_empty A hp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    linarith [entOn_insert_upper A hp i s]

private theorem entOn_lower {p : Word A → ℝ} (hp : p ∈ simplex (Word A)) (s : Finset ι) :
    (∑ i ∈ s, (entropy p - entropy (marginal (complement A i) p))) ≤ entOn A p s := by
  induction s using Finset.induction_on with
  | empty => simp [entOn_empty A hp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    linarith [entOn_insert_lower A hp hi]

/-- Coordinate-complement dependence bounds the total correlation from above. -/
theorem totalCorrelation_le_dependence {p : Word A → ℝ} (hp : p ∈ simplex (Word A)) :
    totalCorrelation A p ≤ dependence A p := by
  have h := entOn_lower A hp Finset.univ
  simp only [entOn_univ, totalCorrelation, dependence, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at *
  linarith

/-- Each coordinate-complement mutual information is at most the total correlation. -/
theorem dependence_le_card_mul_totalCorrelation {p : Word A → ℝ}
    (hp : p ∈ simplex (Word A)) :
    dependence A p ≤ (Fintype.card ι : ℝ) * totalCorrelation A p := by
  have h (i : ι) : entropy (marginal (fun x => x i) p) +
      entropy (marginal (complement A i) p) - entropy p ≤ totalCorrelation A p := by
    rw [complement_entropy A p i, totalCorrelation,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    linarith [entOn_upper A hp (Finset.univ.erase i)]
  simpa only [dependence, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)

theorem totalCorrelation_nonneg {p : Word A → ℝ} (hp : p ∈ simplex (Word A)) :
    0 ≤ totalCorrelation A p := by
  have h := entOn_upper A hp Finset.univ
  rw [entOn_univ] at h
  exact sub_nonneg.mpr h

private theorem entropy_decomposition {κ : Type*} [Fintype κ] {p : α → ℝ}
    {w : κ → ℝ} {q : κ → α → ℝ} (hw : w ∈ simplex κ) (hq : ∀ i, q i ∈ simplex α)
    (he : (∑ i, w i • q i) = p) :
    ∑ i, w i * entropy (q i) ≤ entropy p := by
  have hj (x : α) : ∑ i, w i * Real.negMulLog (q i x) ≤ Real.negMulLog (p x) := by
    have hx : ∑ i, w i * q i x = p x := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he x
    have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (fun i _ => hw.1 i) hw.2 (fun i _ => show 0 ≤ q i x from (hq i).1 x)
    simpa only [smul_eq_mul, hx] using h
  unfold entropy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun x _ => hj x

/-- A finite transcript with the entropy and total-correlation budgets of Lupin (3). -/
theorem exists_posterior_decomposition {σ : ℝ} (hσ : 0 < σ)
    {p : Word A → ℝ} (hp : p ∈ simplex (Word A)) :
    ∃ (κ : Type u) (_ : Fintype κ) (w : κ → ℝ) (q : κ → Word A → ℝ),
      (∀ a, 0 < w a) ∧ w ∈ simplex κ ∧ (∀ a, q a ∈ simplex (Word A)) ∧
      (∑ a, w a • q a) = p ∧ (∀ a, smallCorrelation A σ (q a)) ∧
      entropy p - (∑ a, w a * entropy (q a)) ≤
        (Fintype.card ι : ℝ) * totalCorrelation A p / σ ^ 2 ∧
      (∑ a, w a * totalCorrelation A (q a)) ≤ (Fintype.card ι : ℝ) * totalCorrelation A p := by
  obtain ⟨κ, _, w, q, hwpos, hw, hq, he, hmin⟩ :=
    exists_optimal_decomposition (priced A (σ ^ 2)) (continuous_priced A _).continuousOn hp
  have hprior : (p, priced A (σ ^ 2) p) ∈ fiber (priced A (σ ^ 2)) p :=
    ⟨subset_convexHull ℝ _ ⟨p, hp, rfl⟩, rfl⟩
  have hobj := hmin hprior
  change (∑ a, w a * priced A (σ ^ 2) (q a)) ≤ priced A (σ ^ 2) p at hobj
  simp only [priced, mul_sub, Finset.sum_sub_distrib, mul_left_comm (w _) (σ ^ 2),
    ← Finset.mul_sum] at hobj
  have htc : (∑ a, w a * totalCorrelation A (q a)) ≤ ∑ a, w a * dependence A (q a) :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (totalCorrelation_le_dependence A (hq a))
      (hw.1 a)
  have htc0 : 0 ≤ ∑ a, w a * totalCorrelation A (q a) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw.1 a) (totalCorrelation_nonneg A (hq a))
  have hent := entropy_decomposition hw hq he
  have hcost0 := mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr hent)
  have hbudget := dependence_le_card_mul_totalCorrelation A hp
  refine ⟨κ, ‹Fintype κ›, w, q, hwpos, hw, hq, he, fun a => ?_, ?_, ?_⟩
  · exact smallCorrelation_of_optimal A (hq a)
      (atom_isMinOn (priced A (σ ^ 2)) w q hw hq he hmin a (hwpos a))
  · apply (le_div_iff₀ (sq_pos_of_pos hσ)).2
    linarith
  · linarith

end Networks.LupinPosterior
