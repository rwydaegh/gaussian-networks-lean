import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Basic

/-! Greedy coloring of the bipartite graph of product terms in the game. -/

namespace Capacity.Color

open Finset

variable {E I : Type*} [DecidableEq E] [DecidableEq I]

private def available (row col : E → I) (edges : List E) (color : E → ℕ)
    (a : E) (k : ℕ) : Bool :=
  edges.all fun e => decide ((row e = row a ∨ col e = col a) → color e ≠ k)

private def nextColor (row col : E → I) (D : ℕ) (edges : List E)
    (color : E → ℕ) (a : E) : ℕ :=
  ((List.range (2 * D)).find? (available row col edges color a)).getD 0

/-- Process the edge list from right to left, using the least available color.
The value on edges outside the list has no effect on the coloring. -/
def greedyColor (row col : E → I) (D : ℕ) : List E → E → ℕ
  | [] => fun _ => 0
  | a :: edges =>
      let color := greedyColor row col D edges
      fun e => if e = a then nextColor row col D edges color a else color e

variable [Fintype E]

private theorem filter_card_add_one_le (endpoint : E → I) (a : E) (s : Finset E)
    (ha : a ∉ s) (D : ℕ)
    (hdeg : ∀ i, (univ.filter fun e => endpoint e = i).card ≤ D) :
    (s.filter fun e => endpoint e = endpoint a).card + 1 ≤ D := by
  rw [← card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]
  refine (card_le_card ?_).trans (hdeg (endpoint a))
  intro e he
  rcases mem_insert.mp he with rfl | he
  · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩

private theorem nextColor_spec (row col : E → I) (D : ℕ)
    (hrow : ∀ i, (univ.filter fun e => row e = i).card ≤ D)
    (hcol : ∀ i, (univ.filter fun e => col e = i).card ≤ D)
    (edges : List E) (a : E) (ha : a ∉ edges) (color : E → ℕ) :
    nextColor row col D edges color a < 2 * D ∧
      ∀ e ∈ edges, row e = row a ∨ col e = col a →
        color e ≠ nextColor row col D edges color a := by
  let rowEdges := edges.toFinset.filter fun e => row e = row a
  let colEdges := edges.toFinset.filter fun e => col e = col a
  let used := rowEdges.image color ∪ colEdges.image color
  have ha' : a ∉ edges.toFinset := by simpa using ha
  have hr : rowEdges.card + 1 ≤ D := filter_card_add_one_le row a edges.toFinset ha' D hrow
  have hc : colEdges.card + 1 ≤ D := filter_card_add_one_le col a edges.toFinset ha' D hcol
  have hu : used.card ≤ rowEdges.card + colEdges.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hu' : used.card < (range (2 * D)).card := by
    rw [card_range]
    omega
  obtain ⟨k, hk, hku⟩ := exists_mem_notMem_of_card_lt_card hu'
  have hk_avail : available row col edges color a k = true := by
    simp only [available, List.all_eq_true, decide_eq_true_eq]
    intro e he hconflict heq
    apply hku
    rcases hconflict with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨by simpa using he, h⟩, heq⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨by simpa using he, h⟩, heq⟩)
  have h_exists : ((List.range (2 * D)).find? (available row col edges color a)).isSome :=
    List.find?_isSome.mpr ⟨k, List.mem_range.mpr (mem_range.mp hk), hk_avail⟩
  obtain ⟨c, hc_find⟩ := Option.isSome_iff_exists.mp h_exists
  have hc_lt : c < 2 * D := List.mem_range.mp (List.mem_of_find?_eq_some hc_find)
  have hc_avail : ∀ e ∈ edges, row e = row a ∨ col e = col a → color e ≠ c := by
    simpa only [available, List.all_eq_true, decide_eq_true_eq] using List.find?_some hc_find
  simpa only [nextColor, hc_find, Option.getD_some] using And.intro hc_lt hc_avail

/-- On a duplicate-free list, the greedy coloring stays in range and separates
all distinct edges sharing a row or a column. -/
theorem greedyColor_spec (row col : E → I) (D : ℕ)
    (hrow : ∀ i, (univ.filter fun e => row e = i).card ≤ D)
    (hcol : ∀ i, (univ.filter fun e => col e = i).card ≤ D)
    (edges : List E) (he : edges.Nodup) :
    (∀ e ∈ edges, greedyColor row col D edges e < 2 * D) ∧
    (∀ e ∈ edges, ∀ f ∈ edges, greedyColor row col D edges e = greedyColor row col D edges f →
      (row e = row f ∨ col e = col f) → e = f) := by
  induction edges with
  | nil => simp
  | cons a edges ih =>
      have ⟨ha, he⟩ := List.nodup_cons.mp he
      obtain ⟨h_bound, h_separate⟩ := ih he
      let color := greedyColor row col D edges
      let newColor := nextColor row col D edges color a
      obtain ⟨hnew, havail⟩ := nextColor_spec row col D hrow hcol edges a ha color
      have h_head : greedyColor row col D (a :: edges) a = newColor := by
        simp [greedyColor, newColor, color]
      have h_tail (e : E) (he : e ∈ edges) :
          greedyColor row col D (a :: edges) e = color e := by
        have hne : e ≠ a := fun h => ha (h ▸ he)
        simp [greedyColor, hne, color]
      constructor
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h_head.trans_lt hnew
        · exact (h_tail e he).trans_lt (h_bound e he)
      · intro e he f hf h_color h_conflict
        rcases List.mem_cons.mp he with hea | he'
        · subst e
          rcases List.mem_cons.mp hf with hfa | hf'
          · exact hfa.symm
          · rw [h_head, h_tail f hf'] at h_color
            exact (havail f hf' (h_conflict.elim (fun h => Or.inl h.symm)
              (fun h => Or.inr h.symm)) h_color.symm).elim
        · rcases List.mem_cons.mp hf with hfa | hf'
          · subst f
            rw [h_tail e he', h_head] at h_color
            exact (havail e he' h_conflict h_color).elim
          · rw [h_tail e he', h_tail f hf'] at h_color
            exact h_separate e he' f hf' h_color h_conflict

/-- A bipartite multigraph of degree at most D has a coloring by 2D colors.
On each color class the row and column maps are injective. -/
theorem exists_coloring (row col : E → I) (D : ℕ)
    (hrow : ∀ i, (univ.filter fun e => row e = i).card ≤ D)
    (hcol : ∀ i, (univ.filter fun e => col e = i).card ≤ D) :
    ∃ color : E → Fin (2 * D), ∀ k,
      Set.InjOn row {e | color e = k} ∧ Set.InjOn col {e | color e = k} := by
  let edges := (univ : Finset E).toList
  have hmem (e : E) : e ∈ edges := by simp [edges]
  obtain ⟨hbound, hsep⟩ := greedyColor_spec row col D hrow hcol edges (nodup_toList univ)
  let color (e : E) : Fin (2 * D) := ⟨greedyColor row col D edges e, hbound e (hmem e)⟩
  refine ⟨color, fun k => ⟨?_, ?_⟩⟩
  · intro e he f hf h
    have hc : color e = color f := he.trans hf.symm
    exact hsep e (hmem e) f (hmem f) (congrArg Fin.val hc) (Or.inl h)
  · intro e he f hf h
    have hc : color e = color f := he.trans hf.symm
    exact hsep e (hmem e) f (hmem f) (congrArg Fin.val hc) (Or.inr h)

end Capacity.Color
