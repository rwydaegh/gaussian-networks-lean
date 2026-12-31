import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Compact

/-!
A finite posterior decomposition minimizes a continuous objective at a fixed prior. The
positive-weight posterior laws each minimize the same objective over their own decompositions.
-/

noncomputable section

open scoped BigOperators Classical
open Set

namespace Networks.Posterior

universe u v

/-- Probability vectors on a finite alphabet. -/
def simplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {p | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

theorem isCompact_simplex (α : Type*) [Fintype α] : IsCompact (simplex α) := by
  classical
  have he : simplex α =
      (⋂ x, {p : α → ℝ | 0 ≤ p x}) ∩ {p | ∑ x, p x = 1} := by
    ext p
    simp [simplex]
  refine (isCompact_Icc (a := (0 : α → ℝ)) (b := 1)).of_isClosed_subset ?_
    (fun p hp => ?_)
  · rw [he]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · refine ⟨hp.1, fun x => ?_⟩
    change p x ≤ (1 : ℝ)
    rw [← hp.2]
    exact Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)

variable {α : Type u} [Fintype α]

private abbrev Point (α : Type*) := (α → ℝ) × ℝ

/-- The first coordinate is a law and the second is its objective. -/
def graph (f : (α → ℝ) → ℝ) : Set (Point α) :=
  (fun p => (p, f p)) '' simplex α

/-- The attainable pairs of barycenter and average objective with a fixed prior. -/
def fiber (f : (α → ℝ) → ℝ) (p : α → ℝ) : Set (Point α) :=
  convexHull ℝ (graph f) ∩ {z | z.1 = p}

private theorem isCompact_hull {S : Set (Point α)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hn
    let N := Module.finrank ℝ (Point α) + 1
    let family := simplex (Fin N) ×ˢ Set.pi Set.univ (fun _ : Fin N => S)
    let avg := fun x : (Fin N → ℝ) × (Fin N → Point α) => ∑ i, x.1 i • x.2 i
    have hc : IsCompact family :=
      (isCompact_simplex _).prod (isCompact_univ_pi fun _ => hS)
    have he : convexHull ℝ S = avg '' family := by
      ext target
      constructor
      · intro ht
        obtain ⟨ι, _, z, w, hz, hi, hw, hw₁, heq⟩ :=
          eq_pos_convex_span_of_mem_convexHull ht
        have hcard : Fintype.card ι ≤ N := hi.card_le_finrank_succ.trans
          (Nat.add_le_add_right (vectorSpan ℝ (Set.range z)).finrank_le 1)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcard
        let e := Fintype.equivFin ι
        let w' : Fin (Fintype.card ι + d) → ℝ := Fin.addCases (fun i => w (e.symm i)) (fun _ : Fin d => 0)
        let z' : Fin (Fintype.card ι + d) → Point α := Fin.addCases (fun i => z (e.symm i)) (fun _ : Fin d => z₀)
        have hw' : ∀ i, 0 ≤ w' i := by
          intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa [w'] using (hw (e.symm j)).le
          · simp [w']
        have hz' : ∀ i, z' i ∈ S := by
          intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa [z'] using hz (Set.mem_range_self (e.symm j))
          · simpa [z'] using hz₀
        have hw₁' : ∑ i, w' i = 1 := by
          rw [Fin.sum_univ_add]
          simpa [w', e, Equiv.sum_comp] using hw₁
        have heq' : ∑ i, w' i • z' i = target := by
          rw [Fin.sum_univ_add]
          simpa [w', z'] using (e.symm.sum_comp (fun i => w i • z i)).trans heq
        let r : Fin N ≃ Fin (Fintype.card ι + d) := finCongr hd
        refine ⟨(w' ∘ r, z' ∘ r), ⟨⟨fun i => hw' _, ?_⟩, ?_⟩, ?_⟩
        · simpa only [Function.comp_apply, Equiv.sum_comp] using hw₁'
        · exact fun i _ => hz' _
        · change ∑ i, w' (r i) • z' (r i) = target
          exact (r.sum_comp (fun i => w' i • z' i)).trans heq'
      · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact mem_convexHull_of_exists_fintype w z hw.1 hw.2
          (fun i => hz i (Set.mem_univ i)) rfl
    rw [he]
    exact hc.image (by fun_prop)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, convexHull_empty]
    exact isCompact_empty

theorem mem_hull_of_decomposition (f : (α → ℝ) → ℝ)
    {ι : Type v} [Fintype ι] (w : ι → ℝ) (q : ι → α → ℝ)
    (hw : w ∈ simplex ι) (hq : ∀ i, q i ∈ simplex α) :
    (∑ i, w i • q i, ∑ i, w i * f (q i)) ∈ convexHull ℝ (graph f) := by
  refine mem_convexHull_of_exists_fintype w (fun i => (q i, f (q i))) hw.1 hw.2
    (fun i => ⟨q i, hq i, rfl⟩) ?_
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, smul_eq_mul]

/-- Every continuous objective has a finite optimal decomposition. All listed atoms
have positive weights. -/
theorem exists_optimal_decomposition (f : (α → ℝ) → ℝ)
    (hf : ContinuousOn f (simplex α)) {p : α → ℝ} (hp : p ∈ simplex α) :
    ∃ (ι : Type u) (_ : Fintype ι) (w : ι → ℝ) (q : ι → α → ℝ),
      (∀ i, 0 < w i) ∧ w ∈ simplex ι ∧ (∀ i, q i ∈ simplex α) ∧
      (∑ i, w i • q i) = p ∧
      IsMinOn Prod.snd (fiber f p) (p, ∑ i, w i * f (q i)) := by
  classical
  have hg : IsCompact (graph f) :=
    (isCompact_simplex α).image_of_continuousOn (continuousOn_id.prodMk hf)
  have hc : IsCompact (fiber f p) :=
    (isCompact_hull hg).inter_right (isClosed_eq continuous_fst continuous_const)
  have hn : (fiber f p).Nonempty :=
    ⟨(p, f p), subset_convexHull ℝ (graph f) ⟨p, hp, rfl⟩, rfl⟩
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hn continuous_snd.continuousOn
  obtain ⟨ι, _, a, w, ha, _, hw, hw₁, he⟩ := eq_pos_convex_span_of_mem_convexHull hz.1
  let q := fun i => (a i).1
  have hq : ∀ i, q i ∈ simplex α := by
    intro i
    obtain ⟨p', hp', hp'eq⟩ := ha (Set.mem_range_self i)
    simpa [q, ← hp'eq] using hp'
  have ha₂ : ∀ i, f (q i) = (a i).2 := by
    intro i
    obtain ⟨p', _, hp'eq⟩ := ha (Set.mem_range_self i)
    simp [q, ← hp'eq]
  have h₁ : ∑ i, w i • q i = p := by
    simpa [q, Prod.fst_sum] using (congrArg Prod.fst he).trans hz.2
  have h₂ : (p, ∑ i, w i * f (q i)) = z := by
    apply Prod.ext hz.2.symm
    simpa [ha₂, Prod.snd_sum, smul_eq_mul] using congrArg Prod.snd he
  exact ⟨ι, inferInstance, w, q, hw, ⟨fun i => (hw i).le, hw₁⟩, hq, h₁, h₂.symm ▸ hmin⟩

/-- Refining a positive-weight atom in an optimal decomposition cannot lower its own
average objective. The competitor ranges over its entire convex hull fiber. -/
theorem atom_isMinOn (f : (α → ℝ) → ℝ) {p : α → ℝ} {ι : Type v} [Fintype ι]
    (w : ι → ℝ) (q : ι → α → ℝ) (hw : w ∈ simplex ι)
    (hq : ∀ i, q i ∈ simplex α) (hp : (∑ i, w i • q i) = p)
    (hmin : IsMinOn Prod.snd (fiber f p) (p, ∑ i, w i * f (q i)))
    (i : ι) (hi : 0 < w i) :
    IsMinOn Prod.snd (fiber f (q i)) (q i, f (q i)) := by
  classical
  intro z hz
  let a := fun j => if j = i then z else (q j, f (q j))
  have ha (j : ι) : a j ∈ convexHull ℝ (graph f) := by
    by_cases hj : j = i
    · simpa [a, hj] using hz.1
    · simpa [a, hj] using subset_convexHull ℝ (graph f) ⟨q j, hq j, rfl⟩
  let z' := ∑ j, w j • a j
  have hz' : z' ∈ fiber f p := by
    refine ⟨?_, ?_⟩
    · have h := mem_convexHull_of_exists_fintype w a hw.1 hw.2 ha (rfl : _ = z')
      exact convexHull_min (Set.Subset.rfl) (convex_convexHull ℝ (graph f)) h
    · change z'.1 = p
      rw [show z'.1 = ∑ j, w j • (a j).1 from Prod.fst_sum .., ← hp]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [a, show z.1 = q i from hz.2]
      · simp [a, hj]
  have h := hmin hz'
  change (∑ j, w j * f (q j)) ≤ z'.2 at h
  have hsplit : z'.2 = (∑ j ∈ Finset.univ.erase i, w j * f (q j)) + w i * z.2 := by
    change (∑ j, w j • a j).2 = _
    rw [Prod.snd_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [a, (Finset.mem_erase.mp hj).1, smul_eq_mul]
    · simp [a, smul_eq_mul]
  rw [hsplit, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) hi

/-- A binary observation leaves a posterior as the weighted average of its two conditional laws. -/
theorem binary_split_objective (f : (α → ℝ) → ℝ) {p q₀ q₁ : α → ℝ} {a : ℝ}
    (hopt : IsMinOn Prod.snd (fiber f p) (p, f p))
    (h₀ : q₀ ∈ simplex α) (h₁ : q₁ ∈ simplex α) (ha : a ∈ Icc (0 : ℝ) 1)
    (hp : (1 - a) • q₀ + a • q₁ = p) :
    f p ≤ (1 - a) * f q₀ + a * f q₁ := by
  have hgraph₀ : (q₀, f q₀) ∈ convexHull ℝ (graph f) :=
    subset_convexHull ℝ (graph f) ⟨q₀, h₀, rfl⟩
  have hgraph₁ : (q₁, f q₁) ∈ convexHull ℝ (graph f) :=
    subset_convexHull ℝ (graph f) ⟨q₁, h₁, rfl⟩
  have hconv := convex_convexHull ℝ (graph f) hgraph₀ hgraph₁
    (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a)
  exact hopt (show (p, (1 - a) * f q₀ + a * f q₁) ∈ fiber f p from
    ⟨by simpa [hp, smul_eq_mul] using hconv, rfl⟩)

/-- Shannon entropy in nats, with the convention that zero masses contribute zero. -/
def entropy (p : α → ℝ) : ℝ := ∑ x, Real.negMulLog (p x)

theorem continuous_entropy : Continuous (entropy (α := α)) := by
  unfold entropy
  fun_prop

/-- Finite marginalization along an alphabet map. -/
def marginal {β : Type*} (g : α → β) (p : α → ℝ) (y : β) : ℝ :=
  ∑ x, if g x = y then p x else 0

theorem continuous_marginal {β : Type*} (g : α → β) :
    Continuous (marginal g) := by
  apply continuous_pi
  intro y
  unfold marginal
  refine continuous_finsetSum _ (fun x _ => ?_)
  by_cases hx : g x = y
  · simpa [hx] using continuous_apply x (A := fun _ : α => ℝ)
  · simpa [hx] using (continuous_const : Continuous fun _ : α → ℝ => (0 : ℝ))

variable {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, Fintype (A i)]

/-- The projection onto all coordinates except the given coordinate. -/
def complement (i : ι) (x : ∀ j, A j) (j : {j // j ≠ i}) : A j := x j

/-- Sum of the mutual informations between each coordinate and its complement. -/
def dependence (p : (∀ i, A i) → ℝ) : ℝ :=
  ∑ i, (entropy (marginal (fun x => x i) p) +
    entropy (marginal (complement A i) p) - entropy p)

/-- The entropy-priced objective, up to the prior-dependent constant. -/
def priced (c : ℝ) (p : (∀ i, A i) → ℝ) : ℝ := dependence A p - c * entropy p

theorem continuous_priced (c : ℝ) : Continuous (priced A c) := by
  unfold priced dependence
  refine (continuous_finsetSum _ fun i _ => ?_).sub (continuous_entropy.const_mul c)
  exact ((continuous_entropy.comp (continuous_marginal fun x : ∀ j, A j => x i)).add
    (continuous_entropy.comp (continuous_marginal (complement A i)))).sub continuous_entropy

/-- In a posterior of the optimum, a binary refinement cannot decrease the sum of
the bipartition mutual informations beyond its entropy price. -/
theorem binary_split_priced (c : ℝ) {p q₀ q₁ : (∀ i, A i) → ℝ} {a : ℝ}
    (hopt : IsMinOn Prod.snd (fiber (priced A c) p) (p, priced A c p))
    (h₀ : q₀ ∈ simplex (∀ i, A i)) (h₁ : q₁ ∈ simplex (∀ i, A i))
    (ha : a ∈ Icc (0 : ℝ) 1) (hp : (1 - a) • q₀ + a • q₁ = p) :
    dependence A p - ((1 - a) * dependence A q₀ + a * dependence A q₁) ≤
      c * (entropy p - ((1 - a) * entropy q₀ + a * entropy q₁)) := by
  have h := binary_split_objective _ hopt h₀ h₁ ha hp
  dsimp only [priced] at h
  linarith

/-- For an observation with conditional probability `(1 + h (g x))/2` and
probability `1/2` overall, this is its conditional input law upon success. -/
def tilt {β : Type*} (p : α → ℝ) (g : α → β) (h : β → ℝ) : α → ℝ :=
  fun x => p x * (1 + h (g x))

theorem tilt_mem_simplex {β : Type*} {p : α → ℝ} (hp : p ∈ simplex α)
    (g : α → β) (h : β → ℝ) (hb : ∀ y, -1 ≤ h y)
    (hc : ∑ x, p x * h (g x) = 0) : tilt p g h ∈ simplex α := by
  constructor
  · intro x
    exact mul_nonneg (hp.1 x) (by linarith [hb (g x)])
  · simp only [tilt, mul_add, mul_one, Finset.sum_add_distrib, hp.2, hc, add_zero]

/-- At each optimal posterior the entropy price bounds the dependence lost
by a balanced binary observation made at a single coordinate. -/
theorem local_binary_split_priced (c : ℝ) {p : (∀ i, A i) → ℝ}
    (hp : p ∈ simplex (∀ i, A i))
    (hopt : IsMinOn Prod.snd (fiber (priced A c) p) (p, priced A c p))
    (i : ι) (h : A i → ℝ) (hb : ∀ y, |h y| ≤ 1) (hc : ∑ x, p x * h (x i) = 0) :
    let qMinus := tilt p (fun x => x i) (fun y => -h y)
    let qPlus := tilt p (fun x => x i) h
    dependence A p - (dependence A qMinus + dependence A qPlus) / 2 ≤
      c * (entropy p - (entropy qMinus + entropy qPlus) / 2) := by
  dsimp only
  have h₀ := tilt_mem_simplex hp (fun x => x i) (fun y => -h y)
    (fun y => by linarith [(abs_le.mp (hb y)).2])
    (by simp only [mul_neg, Finset.sum_neg_distrib, hc, neg_zero])
  have h₁ := tilt_mem_simplex hp (fun x => x i) h (fun y => (abs_le.mp (hb y)).1) hc
  have hsplit : (1 - 1 / 2 : ℝ) • tilt p (fun x => x i) (fun y => -h y) +
      (1 / 2 : ℝ) • tilt p (fun x => x i) h = p := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tilt]
    ring
  have hprice := binary_split_priced A c hopt h₀ h₁ (by constructor <;> norm_num) hsplit
  linarith

end Networks.Posterior
