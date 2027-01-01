import Networks.HeatPosteriorTilt

/-! Entropy bounds for coordinate subsets of finite input laws. -/

noncomputable section

open scoped BigOperators Classical
open Finset Set

namespace Networks.HeatPosterior

open Posterior

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem entropy_marginal_of_injective (p : α → ℝ) (g : α → β)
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

theorem entropy_pair_submod {δ : Type*} [Fintype δ] {p : α → ℝ}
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

private theorem entropy_const_unit (p : α → ℝ) (hp : p ∈ simplex α) :
    entropy (marginal (fun _ : α => ()) p) = 0 := by
  simp [entropy, marginal, hp.2]

theorem entropy_pair_le {p : α → ℝ} (hp : p ∈ simplex α) (g : α → β) (h : α → γ) :
    entropy (marginal (fun x => (g x, h x)) p) ≤ entropy (marginal g p) + entropy (marginal h p) := by
  simpa only [Function.comp_def, entropy_const_unit p hp, add_zero] using
    entropy_pair_submod hp g h (fun _ => ()) (fun _ => ()) rfl

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (X : α → ∀ i, A i)

/-- The input word observed on a specified subset of coordinates. -/
def proj (s : Finset ι) (x : α) (j : s) : A j := X x j

/-- Entropy of the selected coordinates under the finite input law. -/
def entOn (p : α → ℝ) (s : Finset ι) : ℝ := entropy (marginal (proj X s) p)

omit [Fintype ι] in
theorem continuous_entOn (s : Finset ι) : Continuous (fun p => entOn X p s) :=
  continuous_entropy.comp (continuous_marginal (proj X s))

omit [Fintype ι] in
theorem entOn_empty {p : α → ℝ} (hp : p ∈ simplex α) : entOn X p ∅ = 0 := by
  let k : (∀ j : (∅ : Finset ι), A j) → Unit := fun _ => ()
  have hk : Function.Injective k :=
    fun x y _ => funext fun j => (Finset.notMem_empty _ j.property).elim
  have he := entropy_marginal_of_injective (marginal (proj X ∅) p) k hk
  rw [marginal_comp] at he
  exact he.symm.trans (entropy_const_unit p hp)

theorem entOn_univ (hX : Function.Injective X) (p : α → ℝ) :
    entOn X p Finset.univ = entropy p :=
  entropy_marginal_of_injective p (proj X Finset.univ)
    (fun _ _ h => hX (funext fun j => congrFun h ⟨j, Finset.mem_univ _⟩))

omit [Fintype ι] in
private theorem entOn_insert_upper {p : α → ℝ} (hp : p ∈ simplex α)
    (i : ι) (s : Finset ι) :
    entOn X p (insert i s) ≤ entOn X p s + entropy (marginal (fun x => X x i) p) := by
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
  have h := entropy_marginal_of_injective (marginal (proj X (insert i s)) p) k hk
  rw [marginal_comp] at h
  change entropy (marginal (proj X (insert i s)) p) ≤ _
  rw [← h]
  exact entropy_pair_le hp (proj X s) (fun x => X x i)

omit [Fintype ι] in
theorem entOn_upper {p : α → ℝ} (hp : p ∈ simplex α) (s : Finset ι) :
    entOn X p s ≤ ∑ i ∈ s, entropy (marginal (fun x => X x i) p) := by
  induction s using Finset.induction_on with
  | empty => simp [entOn_empty X hp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    linarith [entOn_insert_upper X hp i s]

omit [Fintype ι] in
/-- Joint entropy of two observations is the entropy on their union. -/
theorem entOn_union_eq (p : α → ℝ) (s t : Finset ι) :
    entropy (marginal (fun x => (proj X s x, proj X t x)) p) = entOn X p (s ∪ t) := by
  let k (y : ∀ j : (s ∪ t : Finset ι), A j) :=
    ((fun j : s => y ⟨j, Finset.mem_union.mpr (Or.inl j.2)⟩),
      (fun j : t => y ⟨j, Finset.mem_union.mpr (Or.inr j.2)⟩))
  have hk : Function.Injective k := by
    intro x y h
    funext j
    rcases Finset.mem_union.mp j.2 with hj | hj
    · exact congrFun (congrArg Prod.fst h) ⟨j, hj⟩
    · exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩
  have he := entropy_marginal_of_injective (marginal (proj X (s ∪ t)) p) k hk
  rwa [marginal_comp] at he

omit [Fintype ι] in
/-- Submodularity of finite projection entropy. -/
theorem entOn_submod {p : α → ℝ} (hp : p ∈ simplex α) (s t : Finset ι) :
    entOn X p (s ∪ t) + entOn X p (s ∩ t) ≤ entOn X p s + entOn X p t := by
  let k (y : ∀ j : s, A j) (j : (s ∩ t : Finset ι)) : A j :=
    y ⟨j, (Finset.mem_inter.mp j.2).1⟩
  let l (y : ∀ j : t, A j) (j : (s ∩ t : Finset ι)) : A j :=
    y ⟨j, (Finset.mem_inter.mp j.2).2⟩
  have h := entropy_pair_submod hp (proj X s) (proj X t) k l rfl
  rw [entOn_union_eq X p s t] at h
  exact h

/-- The total correlation in nats when the coordinates determine the input. -/
def totalCorrelation (p : α → ℝ) : ℝ :=
  (∑ i, entropy (marginal (fun x => X x i) p)) - entropy p

theorem continuous_totalCorrelation : Continuous (totalCorrelation X) := by
  unfold totalCorrelation
  refine (continuous_finsetSum _ fun i _ => ?_).sub continuous_entropy
  exact continuous_entropy.comp (continuous_marginal fun x => X x i)

theorem totalCorrelation_nonneg (hX : Function.Injective X) {p : α → ℝ}
    (hp : p ∈ simplex α) : 0 ≤ totalCorrelation X p := by
  have h := entOn_upper X hp Finset.univ
  rw [entOn_univ X hX] at h
  exact sub_nonneg.mpr h

/-- Mutual information between the two sides of a partition of the coordinates. -/
def partitionInformation (p : α → ℝ) (s : Finset ι) : ℝ :=
  entOn X p s + entOn X p sᶜ - entropy p

theorem continuous_partitionInformation (s : Finset ι) :
    Continuous (fun p => partitionInformation X p s) :=
  ((continuous_entOn X s).add (continuous_entOn X sᶜ)).sub continuous_entropy

theorem partitionInformation_nonneg (hX : Function.Injective X) {p : α → ℝ}
    (hp : p ∈ simplex α) (s : Finset ι) : 0 ≤ partitionInformation X p s := by
  have h := entOn_submod X hp s sᶜ
  rw [sup_compl_eq_top, inf_compl_eq_bot] at h
  change entOn X p Finset.univ + entOn X p ∅ ≤ _ at h
  rw [entOn_univ X hX, entOn_empty X hp, add_zero] at h
  exact sub_nonneg.mpr h

theorem partitionInformation_le_totalCorrelation {p : α → ℝ}
    (hp : p ∈ simplex α) (s : Finset ι) :
    partitionInformation X p s ≤ totalCorrelation X p := by
  have h := add_le_add (entOn_upper X hp s) (entOn_upper X hp sᶜ)
  rw [← Finset.sum_union disjoint_compl_right, sup_compl_eq_top] at h
  exact sub_le_sub_right h _

end Networks.HeatPosterior
