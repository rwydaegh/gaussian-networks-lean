import Networks.LupinPosterior

/-! Entropy comparisons for binary refinements of a finite law. -/

noncomputable section

open scoped BigOperators Classical
open Finset Set

namespace Networks.HeatPosterior

open Posterior
open LupinPosterior (joint)

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem marginal_sum_mul (p : α → ℝ) (g : α → β) (f : β → ℝ) :
    ∑ y, marginal g p y * f y = ∑ x, p x * f (g x) := by
  simp only [marginal, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

omit [Fintype β] in
theorem marginal_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (g : α → β) (y : β) :
    0 ≤ marginal g p y := by
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hp x]


theorem marginal_sum (p : α → ℝ) (g : α → β) :
    ∑ y, marginal g p y = ∑ x, p x := by
  simpa using marginal_sum_mul p g (fun _ => 1)

omit [Fintype β] in
theorem eq_zero_of_marginal_eq_zero {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    {g : α → β} {y : β} (hy : marginal g p y = 0) {x : α} (hx : g x = y) :
    p x = 0 := by
  have hn : ∀ x ∈ (Finset.univ : Finset α), 0 ≤ if g x = y then p x else 0 :=
    fun x _ => by split <;> simp [hp x]
  have h := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hy x (mem_univ x)
  simpa [hx] using h

omit [Fintype γ] in
theorem marginal_comp (p : α → ℝ) (g : α → β) (h : β → γ) :
    marginal h (marginal g p) = marginal (h ∘ g) p := by
  funext z
  change (∑ y, if h y = z then marginal g p y else 0) = _
  unfold marginal at ⊢
  simpa only [mul_ite, mul_one, mul_zero, Function.comp_apply, marginal] using
    marginal_sum_mul p g (fun y => if h y = z then 1 else 0)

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

/-- Conditional average on a fibre of a finite observation. -/
def scoreGiven (p : α → ℝ) (g : α → β) (f : α → ℝ) (y : β) : ℝ :=
  marginal g (fun x => p x * f x) y / marginal g p y

omit [Fintype γ] in
theorem scoreGiven_joint (p : α → ℝ) (g : α → β) (h : α → γ) (f : β → ℝ) :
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
private theorem marginal_mul_eq_zero {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    {g : α → β} {y : β} (hy : marginal g p y = 0) (f : α → ℝ) :
    marginal g (fun x => p x * f x) y = 0 := by
  unfold marginal
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : g x = y
  · simp [hx, eq_zero_of_marginal_eq_zero hp hy hx]
  · simp [hx]

omit [Fintype β] in
theorem mass_mul_scoreGiven {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (g : α → β) (f : α → ℝ) (y : β) :
    marginal g p y * scoreGiven p g f y = marginal g (fun x => p x * f x) y := by
  by_cases hy : marginal g p y = 0
  · rw [hy, zero_mul, marginal_mul_eq_zero hp hy]
  · exact mul_div_cancel₀ _ hy

/-- The expected conditional average recovers the original mean. -/
theorem binaryAverage_scoreGiven {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (g : α → β) (f : α → ℝ) :
    binaryAverage (marginal g p) (scoreGiven p g f) = binaryAverage p f := by
  simp only [binaryAverage, mass_mul_scoreGiven hp, marginal_sum]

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
  rw [hsplit, mul_add, mul_one, mul_left_comm, mass_mul_scoreGiven hp]

/-- Entropy reduction under a balanced split into two posterior laws. -/
def entropyDrop (p q₀ q₁ : α → ℝ) : ℝ :=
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

theorem entropyDrop_marginal_nonneg (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (g : α → β) (f : α → ℝ) (ε : ℝ) :
    0 ≤ entropyDrop (marginal g p)
      (marginal g (fun x => p x * (1 + -ε * f x)))
      (marginal g (fun x => p x * (1 + ε * f x))) := by
  rw [entropyDrop_marginal p hp]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (marginal_nonneg hp g y)
    (sub_nonneg.mpr Real.binEntropy_le_log_two)

theorem entropyDrop_marginal_comp (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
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

/-- The squared conditional mean of a centered function of the first observation
is at most `σ ^ 2` times its second moment. -/
def SmallCorrelation (σ : ℝ) (p : α → ℝ) (observe : α → β) (rest : α → γ) : Prop :=
  ∀ f : β → ℝ, binaryAverage (marginal observe p) f = 0 →
    binaryAverage (marginal rest p) (fun z => binaryConditionalMean (joint p observe rest) f z ^ 2) ≤
      σ ^ 2 * binaryAverage (marginal observe p) (fun y => f y ^ 2)

/-- The quadratic limit of the entropy comparison gives the centered conditional
expectation bound. The observations need only be functions of a common finite input. -/
theorem smallCorrelation_of_entropyDrop {σ : ℝ} {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (observe : α → β) (rest : α → γ)
    (hcomparison : ∀ f : β → ℝ, binaryAverage (marginal observe p) f = 0 →
      ∀ ε : ℝ, (∀ x, binaryTilt ε (f x) ∈ Icc (0 : ℝ) 1) →
        let q₀ : α → ℝ := fun x => p x * (1 + -ε * f (observe x))
        let q₁ : α → ℝ := fun x => p x * (1 + ε * f (observe x))
        entropyDrop (marginal rest p) (marginal rest q₀) (marginal rest q₁) ≤
          σ ^ 2 * entropyDrop p q₀ q₁) :
    SmallCorrelation σ p observe rest := by
  intro f hc
  rw [← left_joint p observe rest] at hc ⊢
  rw [← right_joint p observe rest]
  apply maximalCorrelation_of_binaryEntropy (joint p observe rest) σ f _ hc
  rw [left_joint, right_joint]
  intro hcenter ε hε
  have h := hcomparison f hcenter ε hε
  dsimp only at h
  change entropyDrop (marginal rest p)
    (marginal rest (fun x => p x * (1 + -ε * (f ∘ observe) x)))
    (marginal rest (fun x => p x * (1 + ε * (f ∘ observe) x))) ≤
      σ ^ 2 * entropyDrop p
        (fun x => p x * (1 + -ε * (f ∘ observe) x))
        (fun x => p x * (1 + ε * (f ∘ observe) x)) at h
  rw [entropyDrop_marginal p hp, scoreGiven_joint, entropyDrop_tilt] at h
  simpa only [binaryTiltInformation, binaryAverage, Function.comp_apply,
    marginal_sum_mul] using h


omit [Fintype β] in
private theorem marginal_sq_score_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (g : α → β) (f : α → ℝ) (y : β) :
    marginal g p y * scoreGiven p g f y ^ 2 ≤ marginal g (fun x => p x * f x ^ 2) y := by
  let m := scoreGiven p g f y
  have h := mass_mul_scoreGiven hp g f y
  change marginal g p y * m = marginal g (fun x => p x * f x) y at h
  change marginal g p y * m ^ 2 ≤ _
  have hsum : (∑ x : α, if g x = y then p x * (f x - m) ^ 2 else 0) =
      marginal g (fun x => p x * f x ^ 2) y -
        2 * m * marginal g (fun x => p x * f x) y + m ^ 2 * marginal g p y := by
    simp only [marginal, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = y
    · simp [hx]; ring
    · simp [hx]
  have hnonneg : 0 ≤ ∑ x : α, if g x = y then p x * (f x - m) ^ 2 else 0 :=
    Finset.sum_nonneg fun x _ => by
      split
      · exact mul_nonneg (hp x) (sq_nonneg _)
      · exact le_rfl
  rw [hsum, ← h] at hnonneg
  linarith only [hnonneg]

/-- Conditional second moments decrease under deterministic coarsening. -/
theorem sq_score_comp_le {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (g : α → β) (h : β → γ) (f : α → ℝ) :
    binaryAverage (marginal (h ∘ g) p) (fun z => scoreGiven p (h ∘ g) f z ^ 2) ≤
      binaryAverage (marginal g p) (fun y => scoreGiven p g f y ^ 2) := by
  let pg := marginal g p
  let v := scoreGiven p g f
  have hm : (fun y => pg y * v y) = marginal g (fun x => p x * f x) :=
    funext (mass_mul_scoreGiven hp g f)
  have he : scoreGiven p (h ∘ g) f = scoreGiven pg h v := by
    funext z
    unfold scoreGiven
    rw [hm, marginal_comp, marginal_comp]
  unfold binaryAverage
  rw [he, ← marginal_comp]
  exact (Finset.sum_le_sum fun z _ => marginal_sq_score_le (marginal_nonneg hp g) h v z).trans_eq
    (by simpa only [mul_one] using marginal_sum_mul (fun y => pg y * v y ^ 2) h (fun _ => 1))

/-- Discarding information from the conditioning observation preserves the bound. -/
theorem SmallCorrelation.comp_rest {δ : Type*} [Fintype δ] {σ : ℝ} {p : α → ℝ}
    {observe : α → β} {rest : α → γ}
    (hc : SmallCorrelation σ p observe rest) (hp : ∀ x, 0 ≤ p x) (h : γ → δ) :
    SmallCorrelation σ p observe (h ∘ rest) := by
  intro f hf
  have hb := hc f hf
  rw [← scoreGiven_joint p observe rest f] at hb
  rw [← scoreGiven_joint p observe (h ∘ rest) f]
  exact (sq_score_comp_le hp rest h (f ∘ observe)).trans hb

end Networks.HeatPosterior
