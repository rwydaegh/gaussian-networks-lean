import Networks.HeatLocalCover
import Networks.HeatPosteriorEntropy

/-! Local entropy bounds for a finite law and a finite observation. -/

noncomputable section

namespace Networks.Heat

open Posterior HeatPosterior
open scoped BigOperators Classical

section Mixture

variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]

theorem marginal_simplex {p : α → ℝ} (hp : p ∈ simplex α) (g : α → β) :
    marginal g p ∈ simplex β :=
  ⟨marginal_nonneg hp.1 g, (marginal_sum p g).trans hp.2⟩

theorem simplex_mix {w : κ → ℝ} (hw : w ∈ simplex κ)
    {q : κ → α → ℝ} (hq : ∀ k, q k ∈ simplex α) :
    (fun x => ∑ k, w k * q k x) ∈ simplex α := by
  refine ⟨fun x => Finset.sum_nonneg fun k _ => mul_nonneg (hw.1 k) ((hq k).1 x), ?_⟩
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum, (hq _).2, mul_one] using hw.2

omit [Fintype β] in
theorem marginal_mix (g : α → β) (w : κ → ℝ) (q : κ → α → ℝ) :
    marginal g (fun x => ∑ k, w k * q k x) = fun y => ∑ k, w k * marginal g (q k) y := by
  funext y
  simp only [marginal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : g x = y <;> simp [h]

omit [Fintype β] in
theorem entropy_mixture_le {w : κ → ℝ} (hw : w ∈ simplex κ)
    {q : κ → α → ℝ} (hq : ∀ k, q k ∈ simplex α) :
    (∑ k, w k * entropy (q k)) ≤ entropy (fun x => ∑ k, w k * q k x) := by
  unfold entropy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (fun k _ => hw.1 k) hw.2 (fun k _ => show 0 ≤ q k x from (hq k).1 x)

end Mixture

section Cover

variable {α ι R : Type*} [Fintype α] [Fintype ι] [Fintype R]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (X : α → ∀ i, A i)

/-- The total correlation of a finite input law on the selected coordinates. -/
def tcOn (p : α → ℝ) (s : Finset ι) : ℝ :=
  (∑ i ∈ s, entropy (marginal (fun x => X x i) p)) - entOn X p s

theorem entOn_singleton (p : α → ℝ) (i : ι) :
    entOn X p {i} = entropy (marginal (fun x => X x i) p) := by
  let k (y : ∀ j : ({i} : Finset ι), A j) : A i := y ⟨i, Finset.mem_singleton_self i⟩
  have hk : Function.Injective k := by
    intro x y he
    funext j
    have hj : j = ⟨i, Finset.mem_singleton_self i⟩ :=
      Subtype.ext (Finset.mem_singleton.mp j.2)
    rw [hj]
    exact he
  have he := entropy_marginal_of_injective (marginal (proj X {i}) p) k hk
  rw [marginal_comp] at he
  simpa [entOn, k, proj, Function.comp_def] using he.symm

theorem sum_tcOn_le {p : α → ℝ} (hp : p ∈ simplex α)
    (s : R → Finset ι) (D : ℕ)
    (hcover : ∀ i, (Finset.univ.filter fun r => i ∈ s r).card ≤ D) :
    (∑ r, tcOn X p (s r)) ≤ (D : ℝ) * tcOn X p Finset.univ := by
  apply sum_cover_le s D hcover
  · simp [tcOn, entOn_empty X hp]
  · intro i
    simp [tcOn, entOn_singleton X p i]
  · intro a b
    have h := Finset.sum_union_inter (s₁ := a) (s₂ := b)
      (f := fun i => entropy (marginal (fun x => X x i) p))
    unfold tcOn
    linarith [entOn_submod X hp a b]

variable {κ : Type*} [Fintype κ]

theorem sum_entropy_drop_on_le {w : κ → ℝ} (hw : w ∈ simplex κ)
    {q : κ → α → ℝ} (hq : ∀ k, q k ∈ simplex α)
    (s : R → Finset ι) (D : ℕ)
    (hcover : ∀ i, (Finset.univ.filter fun r => i ∈ s r).card ≤ D) :
    let p : α → ℝ := fun x => ∑ k, w k * q k x
    (∑ r, (entOn X p (s r) - ∑ k, w k * entOn X (q k) (s r))) ≤
      (D : ℝ) * (entOn X p Finset.univ - ∑ k, w k * entOn X (q k) Finset.univ +
        tcOn X p Finset.univ) := by
  dsimp only
  let p : α → ℝ := fun x => ∑ k, w k * q k x
  let g (t : Finset ι) : ℝ :=
    (∑ i ∈ t, entropy (marginal (fun x => X x i) p)) - ∑ k, w k * entOn X (q k) t
  have hp := simplex_mix hw hq
  have h0 : g ∅ = 0 := by simp [g, entOn_empty X (hq _)]
  have hs (i : ι) : 0 ≤ g {i} := by
    apply sub_nonneg.mpr
    simp only [Finset.sum_singleton, entOn_singleton]
    rw [marginal_mix]
    exact entropy_mixture_le hw fun k => marginal_simplex (hq k) (fun x => X x i)
  have hmod (a b : Finset ι) : g a + g b ≤ g (a ∪ b) + g (a ∩ b) := by
    have h := Finset.sum_union_inter (s₁ := a) (s₂ := b)
      (f := fun i => entropy (marginal (fun x => X x i) p))
    have he := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      mul_le_mul_of_nonneg_left (entOn_submod X (hq k) a b) (hw.1 k))
    simp only [mul_add, Finset.sum_add_distrib] at he
    unfold g
    linarith
  calc
    _ ≤ ∑ r, g (s r) := by
      exact Finset.sum_le_sum fun r _ =>
        sub_le_sub_right (entOn_upper X hp (s r)) _
    _ ≤ (D : ℝ) * g Finset.univ := sum_cover_le s D hcover g h0 hs hmod
    _ = _ := by
      change (D : ℝ) * g Finset.univ = (D : ℝ) *
        (entOn X p Finset.univ - ∑ k, w k * entOn X (q k) Finset.univ +
          tcOn X p Finset.univ)
      unfold g tcOn
      ring

end Cover

end Networks.Heat
