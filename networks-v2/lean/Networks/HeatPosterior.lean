import Networks.HeatPosteriorEntropy
import Networks.HeatPosteriorTilt

/-! A finite posterior that controls correlation within each neighborhood.
Its budget depends on the number of colors that separate the neighborhoods. -/

noncomputable section

open scoped BigOperators Classical
open Finset Set

namespace Networks.HeatPosterior

open Posterior

universe u

variable {α : Type u} [Fintype α]
variable {ι C : Type*} [Fintype ι] [Fintype C]
variable {A : ι → Type*} [∀ i, Fintype (A i)]
variable (X : α → ∀ i, A i) (color : ι → C)

private def colorClass (c : C) : Finset ι := univ.filter (fun i => color i = c)

omit [Fintype C] in
private theorem mem_colorClass (i : ι) (c : C) :
    i ∈ colorClass color c ↔ color i = c := by simp [colorClass]

private def potential (p : α → ℝ) : ℝ :=
  totalCorrelation X p + ∑ c, partitionInformation X p (colorClass color c)

private def pricedPotential (σ : ℝ) (p : α → ℝ) : ℝ :=
  potential X color p - σ ^ 2 * entropy p

private theorem continuous_pricedPotential (σ : ℝ) : Continuous (pricedPotential X color σ) := by
  unfold pricedPotential potential
  apply Continuous.sub _ (continuous_entropy.const_mul _)
  exact (continuous_totalCorrelation X).add
    (continuous_finsetSum _ fun c _ => continuous_partitionInformation X (colorClass color c))

private theorem totalCorrelation_le_potential (hX : Function.Injective X)
    {p : α → ℝ} (hp : p ∈ simplex α) : totalCorrelation X p ≤ potential X color p :=
  le_add_of_nonneg_right (sum_nonneg fun c _ =>
    partitionInformation_nonneg X hX hp (colorClass color c))

private theorem potential_le_card_mul (p : α → ℝ) (hp : p ∈ simplex α) :
    potential X color p ≤ ((Fintype.card C : ℝ) + 1) * totalCorrelation X p := by
  have h := Finset.sum_le_sum (s := (univ : Finset C)) fun c _ =>
    partitionInformation_le_totalCorrelation X hp (colorClass color c)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
  unfold potential
  linarith

private theorem smallCorrelation_color_complement {σ : ℝ} {p : α → ℝ}
    (hp : p ∈ simplex α)
    (hopt : IsMinOn Prod.snd (fiber (pricedPotential X color σ) p)
      (p, pricedPotential X color σ p)) (i : ι) :
    SmallCorrelation σ p (fun x => X x i) (proj X (colorClass color (color i))ᶜ) := by
  apply smallCorrelation_of_entropyDrop hp.1
  intro f hcenter ε hε
  dsimp only
  let k : α → ℝ := fun x => f (X x i)
  let q₀ : α → ℝ := fun x => p x * (1 + -ε * f (X x i))
  let q₁ : α → ℝ := fun x => p x * (1 + ε * f (X x i))
  let full := entropyDrop p q₀ q₁
  let coord (j : ι) := entropyDrop (marginal (fun x => X x j) p)
    (marginal (fun x => X x j) q₀) (marginal (fun x => X x j) q₁)
  let side (s : Finset ι) := entropyDrop (marginal (proj X s) p)
    (marginal (proj X s) q₀) (marginal (proj X s) q₁)
  let drop (c : C) := side (colorClass color c) + side (colorClass color c)ᶜ - full
  have hcenter' : ∑ x, p x * (ε * f (X x i)) = 0 := by
    simp_rw [mul_left_comm _ ε]
    rw [← Finset.mul_sum, ← marginal_sum_mul p (fun x => X x i) f]
    change ε * binaryAverage (marginal (fun x => X x i) p) f = 0
    rw [hcenter, mul_zero]
  have hbounds (y : A i) : -1 ≤ ε * f y ∧ ε * f y ≤ 1 := by
    have hy := hε y
    simp only [binaryTilt, Set.mem_Icc] at hy
    constructor <;> linarith [hy.1, hy.2]
  have h₀ : q₀ ∈ simplex α :=
    tilt_mem_simplex hp (fun x => X x i) (fun y => -ε * f y)
      (fun y => by rw [neg_mul]; linarith [(hbounds y).2])
      (by simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, hcenter', neg_zero])
  have h₁ : q₁ ∈ simplex α :=
    tilt_mem_simplex hp (fun x => X x i) (fun y => ε * f y)
      (fun y => (hbounds y).1) hcenter'
  have hsplit : (1 - 1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁ = p := by
    funext x
    simp only [q₀, q₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hprice := binary_split_objective _ hopt h₀ h₁ (by constructor <;> norm_num) hsplit
  have hdrop : potential X color p - (potential X color q₀ + potential X color q₁) / 2 ≤
      σ ^ 2 * full := by
    dsimp only [pricedPotential] at hprice
    unfold full entropyDrop
    linarith
  have htc : totalCorrelation X p -
      (totalCorrelation X q₀ + totalCorrelation X q₁) / 2 = (∑ j, coord j) - full := by
    simp only [totalCorrelation, coord, full, entropyDrop, Finset.sum_sub_distrib,
      ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  have hparts : (∑ c, partitionInformation X p (colorClass color c)) -
      ((∑ c, partitionInformation X q₀ (colorClass color c)) +
        (∑ c, partitionInformation X q₁ (colorClass color c))) / 2 = ∑ c, drop c := by
    simp only [partitionInformation, entOn, drop, side, full, entropyDrop,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  have hcoord : coord i = full := by
    simpa only [coord, full, q₀, q₁] using
      entropyDrop_marginal_comp p hp.1 (fun x => X x i) f ε
  have hcoord0 (j : ι) : 0 ≤ coord j := by
    simpa only [coord, q₀, q₁, k] using
      entropyDrop_marginal_nonneg p hp.1 (fun x => X x j) k ε
  have htc0 : 0 ≤ (∑ j, coord j) - full := by
    rw [← hcoord]
    exact sub_nonneg.mpr (Finset.single_le_sum (fun j _ => hcoord0 j) (mem_univ i))
  have hside0 (s : Finset ι) : 0 ≤ side s := by
    simpa only [side, q₀, q₁, k] using
      entropyDrop_marginal_nonneg p hp.1 (proj X s) k ε
  have hside (s : Finset ι) (hi : i ∈ s) : side s = full := by
    simpa only [side, full, q₀, q₁, proj] using
      entropyDrop_marginal_comp p hp.1 (proj X s) (fun y => f (y ⟨i, hi⟩)) ε
  have hc (c : C) : 0 ≤ drop c := by
    by_cases hi : i ∈ colorClass color c
    · dsimp only [drop]
      rw [hside _ hi]
      linarith [hside0 (colorClass color c)ᶜ]
    · dsimp only [drop]
      rw [hside _ (Finset.mem_compl.mpr hi)]
      linarith [hside0 (colorClass color c)]
  have heq : drop (color i) = side (colorClass color (color i))ᶜ := by
    dsimp only [drop]
    rw [hside _ ((mem_colorClass color i (color i)).2 rfl)]
    ring
  have hsum : side (colorClass color (color i))ᶜ ≤ ∑ c, drop c := by
    rw [← heq]
    exact Finset.single_le_sum (fun c _ => hc c) (mem_univ _)
  change side (colorClass color (color i))ᶜ ≤ σ ^ 2 * full
  unfold potential at hdrop
  linarith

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

private theorem smallCorrelation_neighborhood {J : Type*} (S : J → Finset ι)
    (hcolor : ∀ j, Set.InjOn color ↑(S j)) {σ : ℝ} {p : α → ℝ}
    (hp : p ∈ simplex α)
    (hopt : IsMinOn Prod.snd (fiber (pricedPotential X color σ) p)
      (p, pricedPotential X color σ p))
    (j : J) (i : ι) (hi : i ∈ S j) :
    SmallCorrelation σ p (fun x => X x i) (proj X ((S j).erase i)) := by
  have hsub : (S j).erase i ⊆ (colorClass color (color i))ᶜ := by
    intro k hk
    obtain ⟨hne, hk⟩ := Finset.mem_erase.mp hk
    exact Finset.mem_compl.mpr fun hmem => hne
      (hcolor j hk hi ((mem_colorClass color k (color i)).mp hmem))
  let restrict (f : ∀ k : ((colorClass color (color i))ᶜ : Finset ι), A k)
      (k : ((S j).erase i : Finset ι)) : A k := f ⟨k, hsub k.2⟩
  have hr : restrict ∘ proj X (colorClass color (color i))ᶜ = proj X ((S j).erase i) :=
    rfl
  rw [← hr]
  exact SmallCorrelation.comp_rest (smallCorrelation_color_complement X color hp hopt i)
    hp.1 restrict

/-- A common finite observation controls the correlation of each coordinate with
the other coordinates of each of its neighborhoods. Its combined cost is bounded by the
prior total correlation times one plus the number of colors. -/
theorem exists_local_posterior_decomposition {J : Type*} (S : J → Finset ι)
    (hcolor : ∀ j, Set.InjOn color ↑(S j)) (hX : Function.Injective X)
    {σ : ℝ} (hσ : 0 < σ) {p : α → ℝ} (hp : p ∈ simplex α) :
    ∃ (κ : Type u) (_ : Fintype κ) (w : κ → ℝ) (q : κ → α → ℝ),
      (∀ a, 0 < w a) ∧ w ∈ simplex κ ∧ (∀ a, q a ∈ simplex α) ∧
      (∑ a, w a • q a) = p ∧
      (∀ (a : κ) (j : J) (i : ι), i ∈ S j → SmallCorrelation σ (q a) (fun x => X x i)
        (proj X ((S j).erase i))) ∧
      ((∑ a, w a * totalCorrelation X (q a)) +
        σ ^ 2 * (entropy p - ∑ a, w a * entropy (q a)) ≤
          ((Fintype.card C : ℝ) + 1) * totalCorrelation X p) ∧
      (entropy p - ∑ a, w a * entropy (q a)) ≤
        ((Fintype.card C : ℝ) + 1) * totalCorrelation X p / σ ^ 2 ∧
      (∑ a, w a * totalCorrelation X (q a)) ≤
        ((Fintype.card C : ℝ) + 1) * totalCorrelation X p := by
  obtain ⟨κ, _, w, q, hwpos, hw, hq, he, hmin⟩ :=
    exists_optimal_decomposition (pricedPotential X color σ)
      (continuous_pricedPotential X color σ).continuousOn hp
  have hprior : (p, pricedPotential X color σ p) ∈ fiber (pricedPotential X color σ) p :=
    ⟨subset_convexHull ℝ _ ⟨p, hp, rfl⟩, rfl⟩
  have hobj := hmin hprior
  change (∑ a, w a * pricedPotential X color σ (q a)) ≤ pricedPotential X color σ p at hobj
  simp only [pricedPotential, mul_sub, Finset.sum_sub_distrib, mul_left_comm (w _) (σ ^ 2),
    ← Finset.mul_sum] at hobj
  have htc : (∑ a, w a * totalCorrelation X (q a)) ≤ ∑ a, w a * potential X color (q a) :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (totalCorrelation_le_potential X color hX (hq a)) (hw.1 a)
  have htc0 : 0 ≤ ∑ a, w a * totalCorrelation X (q a) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw.1 a) (totalCorrelation_nonneg X hX (hq a))
  have hcost0 := mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr (entropy_decomposition hw hq he))
  have hbudget := potential_le_card_mul X color p hp
  refine ⟨κ, ‹Fintype κ›, w, q, hwpos, hw, hq, he, fun a j i hi => ?_, ?_, ?_, ?_⟩
  · exact smallCorrelation_neighborhood X color S hcolor (hq a)
      (atom_isMinOn (pricedPotential X color σ) w q hw hq he hmin a (hwpos a)) j i hi
  · linarith
  · apply (le_div_iff₀ (sq_pos_of_pos hσ)).2
    linarith
  · linarith

end Networks.HeatPosterior
