import Networks.HeatLocalEntropy

/-! The mutual information between one input word and its neighborhood is
bounded by the total correlation within that neighborhood. -/

noncomputable section

open scoped BigOperators Classical

namespace Networks.HeatPosterior

open Posterior

variable {α ι : Type*} [Fintype α] [dec : DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (X : α → ∀ i, A i)

private theorem entropy_eq_of_fintype {β : Type*} (p : β → ℝ) (F₁ F₂ : Fintype β) :
    @entropy β F₁ p = @entropy β F₂ p := by
  rw [Subsingleton.elim F₁ F₂]

/-- Separating one coordinate from the other coordinates preserves joint entropy. -/
theorem entropy_coordinate_rest (p : α → ℝ) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    entropy (marginal (fun x => (X x i, proj X (@Finset.erase ι dec s i) x)) p) =
      entOn X p s := by
  let t := @Finset.erase ι dec s i
  let k (y : ∀ j : s, A j) :=
    (y ⟨i, hi⟩, fun j : t => y ⟨j, ((@Finset.mem_erase ι dec j i s).mp j.2).2⟩)
  have hk : Function.Injective k := by
    intro x y he
    funext j
    by_cases hj : (j : ι) = i
    · have hje : j = ⟨i, hi⟩ := Subtype.ext hj
      rw [hje]
      exact congrArg Prod.fst he
    · exact congrFun (congrArg Prod.snd he) ⟨j, (@Finset.mem_erase ι dec j i s).mpr ⟨hj, j.2⟩⟩
  have hcomp : k ∘ proj X s = (fun x => (X x i, proj X t x)) := rfl
  rw [← hcomp, ← marginal_comp]
  calc
    _ = entropy (marginal (proj X s) p) := entropy_marginal_of_injective _ _ hk
    _ = entOn X p s := by
      unfold entOn
      apply entropy_eq_of_fintype

theorem coordinateInformation_le_tcOn {p : α → ℝ} (hp : p ∈ simplex α)
    {s : Finset ι} {i : ι} (hi : i ∈ s) :
    entropy (marginal (fun x => X x i) p) +
        entropy (marginal (proj X (@Finset.erase ι dec s i)) p) -
        entropy (marginal (fun x => (X x i, proj X (@Finset.erase ι dec s i) x)) p) ≤
      Heat.tcOn X p s := by
  rw [entropy_coordinate_rest X p hi, Heat.tcOn]
  let f (j : ι) := entropy (marginal (fun x => X x j) p)
  let t := @Finset.erase ι dec s i
  have h : entOn X p t ≤ ∑ j ∈ t, f j := entOn_upper X hp t
  have hs : (∑ j ∈ t, f j) + f i = ∑ j ∈ s, f j :=
    Finset.sum_erase_add s f hi
  have he : entropy (marginal (proj X t) p) = entOn X p t := by
    unfold entOn
    apply entropy_eq_of_fintype
  rw [he]
  change f i + entOn X p t - entOn X p s ≤ (∑ j ∈ s, f j) - entOn X p s
  linarith

end Networks.HeatPosterior
