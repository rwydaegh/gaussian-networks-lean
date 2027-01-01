import Networks.PackingBase
import Networks.GapCore

/-! Locality and degree of the packing graph without readout vertices. -/

noncomputable section

namespace Networks.Packing.Test

open scoped Classical

variable {Q : Type} {A : Q → Type} {k d : ℕ} (S : Test Q A k)

/-- Each edge stays in a question block or follows the given orientation
of an edge between questions. -/
theorem oldRel_questions {v w : Old Q k} (h : S.OldRel v w) :
    v.1.1 = w.1.1 ∨ (v.1.1,w.1.1) ∈ S.H := by
  rcases h with ⟨j,s,r,_,rfl,rfl⟩ | ⟨x,t,s,_,rfl,rfl⟩ |
    ⟨x,t,a,u,_,_,rfl,rfl⟩ | ⟨x,y,t,u,hxy,_,rfl,rfl⟩ | ⟨x,y,t,a,b,hxy,_,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr hxy
  · exact Or.inr hxy

/-- Count candidate edges incident at a fixed vertex, using the other
endpoint to enumerate them. A question has one anchor clique and `k+1`
copy cliques. Each clique contains `k+1` vertices. -/
private theorem count_endpoints {α : Type} (x : Q) (N : Finset Q) (hN : N.card ≤ d)
    (f : Old Q k → α) (E : Finset α)
    (h : ∀ e ∈ E, ∃ w, f w = e ∧ (w.1.1 = x ∨ w.1.1 ∈ N)) :
    E.card ≤ (d + 1) * (k + 2) * (k + 1) := by
  let B : Finset (Old Q k) := ((insert x N) ×ˢ Finset.univ) ×ˢ Finset.univ
  have he : E ⊆ B.image f := by
    intro e he
    obtain ⟨w, hw, hq⟩ := h e he
    exact Finset.mem_image.mpr ⟨w, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_insert.mpr hq, Finset.mem_univ _⟩, Finset.mem_univ _⟩, hw⟩
  have hcard : (insert x N).card ≤ d + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hN 1)
  refine (Finset.card_le_card he).trans (Finset.card_image_le.trans ?_)
  simp only [B, Finset.card_product, Finset.card_univ, Fintype.card_option, Slot, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)

/-- Uniform bounds for both orientations of incidence in the ordinary graph. -/
theorem oldEdges_degree [Fintype Q] {d : ℕ} (h : S.Degree d) :
    (∀ v, (S.oldEdges.filter fun e => e.1 = v).card ≤ (d+1)*(k+2)*(k+1)) ∧
    (∀ v, (S.oldEdges.filter fun e => e.2 = v).card ≤ (d+1)*(k+2)*(k+1)) := by
  constructor
  · intro v
    let N := (S.H.filter fun e => e.1 = v.1.1).image Prod.snd
    have hN : N.card ≤ d := Finset.card_image_le.trans (h.1 v.1.1)
    apply count_endpoints v.1.1 N hN (fun w : Old Q k => (v,w))
    rintro ⟨u,w⟩ he
    obtain ⟨he, hu⟩ := Finset.mem_filter.mp he
    change u = v at hu
    subst u
    refine ⟨w,rfl,?_⟩
    rcases S.oldRel_questions ((S.mem_oldEdges v w).mp he) with hq | hq
    · exact Or.inl hq.symm
    · exact Or.inr (Finset.mem_image.mpr ⟨(v.1.1,w.1.1),
        Finset.mem_filter.mpr ⟨hq,rfl⟩,rfl⟩)
  · intro v
    let N := (S.H.filter fun e => e.2 = v.1.1).image Prod.fst
    have hN : N.card ≤ d := Finset.card_image_le.trans (h.2 v.1.1)
    apply count_endpoints v.1.1 N hN (fun w : Old Q k => (w,v))
    rintro ⟨w,u⟩ he
    obtain ⟨he, hu⟩ := Finset.mem_filter.mp he
    change u = v at hu
    subst u
    refine ⟨w,rfl,?_⟩
    rcases S.oldRel_questions ((S.mem_oldEdges w v).mp he) with hq | hq
    · exact Or.inl hq
    · exact Or.inr (Finset.mem_image.mpr ⟨(w.1.1,v.1.1),
        Finset.mem_filter.mpr ⟨hq,rfl⟩,rfl⟩)

/-- The designated cliques have all their ascending slot edges. -/
theorem oldEdges_clique [Fintype Q] (j : Clique Q k) :
    GapCore.cliqueEdges j ⊆ S.oldEdges := by
  intro e he
  simp only [GapCore.cliqueEdges, Expansion.clique, Finset.mem_image, Finset.mem_filter] at he
  obtain ⟨⟨s,r⟩,hs,rfl⟩ := he
  exact (S.mem_oldEdges _ _).mpr (Or.inl ⟨j,s,r,hs.2,rfl,rfl⟩)

end Networks.Packing.Test
