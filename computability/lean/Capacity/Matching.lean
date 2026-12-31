import Capacity.Color
import Capacity.Ties
import Mathlib.Basic.PEquiv
import Mathlib.Data.Fintype.Prod

/-! Each color class of the signed bipartite graph gives a partial permutation. -/

namespace Capacity.Matching

open Finset
open scoped BigOperators

noncomputable section

variable {E I J : Type*}

private def select (color : E → J) (key value : E → I) (j : J) (i : I) : Option I := by
  classical
  exact if h : ∃ e, color e = j ∧ key e = i then some (value (Classical.choose h)) else none

private theorem select_eq_some (color : E → J) (key value : E → I)
    (j : J) (hkey : Set.InjOn key {e | color e = j}) (i k : I) :
    select color key value j i = some k ↔ ∃ e, color e = j ∧ key e = i ∧ value e = k := by
  classical
  unfold select
  split
  · rename_i h
    obtain ⟨hc, hi⟩ := Classical.choose_spec h
    constructor
    · intro he
      exact ⟨Classical.choose h, hc, hi, Option.some.inj he⟩
    · rintro ⟨e, he, hei, hek⟩
      have h_unique : Classical.choose h = e := hkey hc he (hi.trans hei.symm)
      rw [h_unique, hek]
  · rename_i h
    constructor
    · simp
    · rintro ⟨e, he, hei, _⟩
      exact (h ⟨e, he, hei⟩).elim

private def matching (color : E → J) (row col : E → I) (j : J)
    (hrow : Set.InjOn row {e | color e = j})
    (hcol : Set.InjOn col {e | color e = j}) : I ≃. I where
  toFun := select color row col j
  invFun := select color col row j
  inv i k := by
    rw [select_eq_some color col row j hcol, select_eq_some color row col j hrow]
    constructor <;> rintro ⟨e, he, h₁, h₂⟩ <;> exact ⟨e, he, h₂, h₁⟩

private theorem partial_apply_eq_some (color : E → J) (row col : E → I) (j : J)
    (hrow : Set.InjOn row {e | color e = j}) (hcol : Set.InjOn col {e | color e = j})
    (i k : I) :
    matching color row col j hrow hcol i = some k ↔
      ∃ e, color e = j ∧ row e = i ∧ col e = k :=
  select_eq_some color row col j hrow i k

variable [Fintype E] [Fintype I]

private theorem partial_sum [DecidableEq J] (color : E → J) (row col : E → I) (j : J)
    (hrow : Set.InjOn row {e | color e = j}) (hcol : Set.InjOn col {e | color e = j})
    (F : I → I → ℝ) :
    (∑ i, (matching color row col j hrow hcol i).casesOn 0 fun k => F i k) =
      ∑ e ∈ univ.filter (fun e => color e = j), F (row e) (col e) := by
  classical
  let f := matching color row col j hrow hcol
  symm
  apply sum_of_injOn row
  · intro e he e' he' h
    exact hrow (mem_filter.mp he).2 (mem_filter.mp he').2 h
  · exact fun _ _ => mem_univ _
  · intro i _ hi
    have hn : f i = none := by
      cases hfi : f i with
      | none => rfl
      | some k =>
          obtain ⟨e, he, hei, _⟩ :=
            (partial_apply_eq_some color row col j hrow hcol i k).mp hfi
          exact (hi ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩, hei⟩).elim
    change (f i).casesOn 0 (F i) = (0 : ℝ)
    rw [hn]
  · intro e he
    have hp := (partial_apply_eq_some color row col j hrow hcol (row e) (col e)).mpr
      ⟨e, (mem_filter.mp he).2, rfl, rfl⟩
    rw [hp]

omit [Fintype I] in
private theorem sign_fiber_card (sign : E → Bool) (endpoint : E → I) [DecidableEq I]
    (s : Bool) (i : I) :
    ((univ : Finset {e : E // sign e = s}).filter fun e => endpoint e.val = i).card =
      (univ.filter fun e => sign e = s ∧ endpoint e = i).card := by
  classical
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _, e.prop, (mem_filter.mp he).2⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro e he
    have h := (mem_filter.mp he).2
    exact ⟨⟨e, h.1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩, rfl⟩

omit [Fintype E] [Fintype I] in
private theorem signed_color_injective {D : ℕ} (sign : E → Bool) (endpoint : E → I)
    (c : ∀ s, {e : E // sign e = s} → Fin (2 * D))
    (h : ∀ s k, Set.InjOn (fun e : {e : E // sign e = s} => endpoint e.val)
      {e | c s e = k}) (j : Bool × Fin (2 * D)) :
    Set.InjOn endpoint {e | (sign e, c (sign e) ⟨e, rfl⟩) = j} := by
  intro e he e' he' hk
  have he_sign : sign e = j.1 := congrArg Prod.fst he
  have he'_sign : sign e' = j.1 := congrArg Prod.fst he'
  have he_color : c j.1 ⟨e, he_sign⟩ = j.2 := by
    cases j
    cases he_sign
    exact congrArg Prod.snd he
  have he'_color : c j.1 ⟨e', he'_sign⟩ = j.2 := by
    cases j
    cases he'_sign
    exact congrArg Prod.snd he'
  exact congrArg Subtype.val (h j.1 j.2 he_color he'_color hk)

/-- Color each sign class separately, replace each matching by its partial
permutation, and preserve the signed edge sum for every kernel F. -/
theorem exists_signed_matchings (sign : E → Bool) (row col : E → I) [DecidableEq I]
    (D : ℕ)
    (hrow : ∀ s i, (univ.filter fun e => sign e = s ∧ row e = i).card ≤ D)
    (hcol : ∀ s i, (univ.filter fun e => sign e = s ∧ col e = i).card ≤ D) :
    ∃ f : Bool × Fin (2 * D) → I ≃. I, ∀ F : I → I → ℝ,
      (∑ j, Ties.sign j.1 * (∑ i, (f j i).casesOn 0 fun k => F i k)) =
        ∑ e, Ties.sign (sign e) * F (row e) (col e) := by
  classical
  have h_exists (s : Bool) := Color.exists_coloring
    (fun e : {e : E // sign e = s} => row e.val) (fun e => col e.val) D
    (fun i => (sign_fiber_card sign row s i).le.trans (hrow s i))
    (fun i => (sign_fiber_card sign col s i).le.trans (hcol s i))
  choose c hc using h_exists
  let color (e : E) : Bool × Fin (2 * D) := (sign e, c (sign e) ⟨e, rfl⟩)
  let f (j : Bool × Fin (2 * D)) := matching color row col j
    (signed_color_injective sign row c (fun s k => (hc s k).1) j)
    (signed_color_injective sign col c (fun s k => (hc s k).2) j)
  refine ⟨f, fun F => ?_⟩
  calc
    _ = ∑ j : Bool × Fin (2 * D), Ties.sign j.1 *
        ∑ e ∈ univ.filter (fun e => color e = j), F (row e) (col e) := by
      refine sum_congr rfl fun j _ => congrArg (Ties.sign j.1 * ·) ?_
      simpa only [f] using partial_sum color row col j
        (signed_color_injective sign row c (fun s k => (hc s k).1) j)
        (signed_color_injective sign col c (fun s k => (hc s k).2) j) F
    _ = ∑ j : Bool × Fin (2 * D), ∑ e ∈ univ.filter (fun e => color e = j),
        Ties.sign (sign e) * F (row e) (col e) := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      rw [← show sign e = j.1 from congrArg Prod.fst (mem_filter.mp he).2]
    _ = _ := sum_fiberwise univ color _

end

end Capacity.Matching
