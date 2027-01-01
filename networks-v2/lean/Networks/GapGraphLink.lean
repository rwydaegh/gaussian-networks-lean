import Networks.GapCopies
import Networks.HeatInterface

/-! Relabel clique indices and take disjoint copies of a bounded projection graph. -/

noncomputable section

namespace Networks.GapCore

open Expansion.Projection
open scoped Classical

variable {J K T B : Type}

private def vertexRelabel (f : J ≃ K) : Vertex J T ≃ Vertex K T :=
  f.prodCongr (Equiv.refl T)

private def edgeRelabel (f : J ≃ K) :
    (Vertex J T × Vertex J T) ≃ (Vertex K T × Vertex K T) :=
  (vertexRelabel f).prodCongr (vertexRelabel f)

/-- Rename the cliques without changing slot labels or edge orientation. -/
def relabelEdges (f : J ≃ K) (E : EdgeSet J T) : EdgeSet K T :=
  E.map (edgeRelabel f).toEmbedding

@[simp] theorem mem_relabelEdges (f : J ≃ K) (E : EdgeSet J T) (v w : Vertex K T) :
    (v,w) ∈ relabelEdges f E ↔ ((f.symm v.1,v.2),(f.symm w.1,w.2)) ∈ E := by
  change (v,w) ∈ E.map (edgeRelabel f).toEmbedding ↔ (edgeRelabel f).symm (v,w) ∈ E
  constructor
  · intro hm
    obtain ⟨e, he, h⟩ := Finset.mem_map.mp hm
    change edgeRelabel f e = (v,w) at h
    simpa [← h] using he
  · intro hm
    exact Finset.mem_map.mpr ⟨_, hm, (edgeRelabel f).apply_symm_apply _⟩

theorem perfect_relabel [Fintype T] (f : J ≃ K) {E : EdgeSet J T} (h : Perfect E) :
    Perfect (relabelEdges f E) := by
  obtain ⟨n, hn, P, hr, he⟩ := h
  let Q : Vertex K T → Assignment (Fin n) := fun v => P (f.symm v.1,v.2)
  refine ⟨n, hn, Q, fun v => hr (f.symm v.1,v.2), ?_⟩
  rintro ⟨v,w⟩ hm
  exact he ((f.symm v.1,v.2),(f.symm w.1,w.2)) ((mem_relabelEdges f E v w).mp hm)

theorem sound_relabel [Fintype J] [Fintype K] [Fintype T]
    (f : J ≃ K) {E : EdgeSet J T} {δ : ℝ} (h : Sound E δ) :
    Sound (relabelEdges f E) δ := by
  intro n hn P
  let Q : Vertex J T → Assignment (Fin n) := fun v => P (f v.1,v.2)
  have hc : Fintype.card (Vertex J T) = Fintype.card (Vertex K T) :=
    Fintype.card_congr (vertexRelabel f)
  have hd : defect E Q = defect (relabelEdges f E) P := by
    unfold defect relabelEdges Expansion.loss
    rw [Finset.sum_map]
    congr 1
    exact Equiv.sum_comp f (fun k : K => Capacity.Edge.sqNorm ((∑ t : T, (P (k,t)).val) - 1))
  rw [← hc, ← hd]
  exact h n hn Q

theorem clique_subset_relabel [Fintype T] [LinearOrder T]
    (f : J ≃ K) {E : EdgeSet J T} (h : ∀ j, cliqueEdges j ⊆ E) (k : K) :
    cliqueEdges k ⊆ relabelEdges f E := by
  intro e he
  simp only [cliqueEdges, Expansion.clique, Finset.mem_image] at he
  obtain ⟨p, hp, rfl⟩ := he
  apply (mem_relabelEdges _ _ _ _).mpr
  apply h (f.symm k)
  simp only [cliqueEdges, Expansion.clique, Finset.mem_image]
  exact ⟨p, hp, rfl⟩

theorem mem_copyEdges_iff [Fintype B] (E : EdgeSet J T)
    (v w : Vertex (B × J) T) :
    (v,w) ∈ copyEdges E ↔
      v.1.1 = w.1.1 ∧ ((v.1.2,v.2),(w.1.2,w.2)) ∈ E := by
  rcases v with ⟨⟨b,i⟩,s⟩
  rcases w with ⟨⟨c,j⟩,t⟩
  unfold copyEdges
  constructor
  · intro he
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp he
    obtain ⟨e, hm, hf⟩ := Finset.mem_map.mp hd
    have h₁ := congrArg (fun u : Vertex (B × J) T × Vertex (B × J) T => u.1.1.1) hf
    have h₂ := congrArg (fun u : Vertex (B × J) T × Vertex (B × J) T => u.2.1.1) hf
    have h₃ := congrArg (fun u : Vertex (B × J) T × Vertex (B × J) T =>
      ((u.1.1.2,u.1.2),(u.2.1.2,u.2.2))) hf
    change d = b at h₁
    change d = c at h₂
    change e = ((i,s),(j,t)) at h₃
    exact ⟨h₁.symm.trans h₂, h₃ ▸ hm⟩
  · rintro ⟨h, he⟩
    change b = c at h
    subst c
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_map.mpr ⟨_, he, rfl⟩⟩

section Degree

variable [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]
variable [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]

theorem indegree_relabel (f : J ≃ K) (E : EdgeSet J T) (v : Vertex K T) :
    (Heat.incoming (relabelEdges f E) v).card =
      (Heat.incoming E (f.symm v.1,v.2)).card := by
  have he : Heat.incoming (relabelEdges f E) v =
      (Heat.incoming E (f.symm v.1,v.2)).map (vertexRelabel f).toEmbedding := by
    ext w
    simp only [Heat.mem_incoming, mem_relabelEdges, Finset.mem_map]
    constructor
    · intro hw
      refine ⟨(f.symm w.1,w.2), hw, ?_⟩
      change (f (f.symm w.1),w.2) = w
      simp
    · rintro ⟨u, hu, rfl⟩
      simpa [vertexRelabel] using hu
  rw [he, Finset.card_map]

theorem outdegree_relabel (f : J ≃ K) (E : EdgeSet J T) (v : Vertex K T) :
    (Heat.outgoing (relabelEdges f E) v).card =
      (Heat.outgoing E (f.symm v.1,v.2)).card := by
  have he : Heat.outgoing (relabelEdges f E) v =
      (Heat.outgoing E (f.symm v.1,v.2)).map (vertexRelabel f).toEmbedding := by
    ext w
    simp only [Heat.mem_outgoing, mem_relabelEdges, Finset.mem_map]
    constructor
    · intro hw
      refine ⟨(f.symm w.1,w.2), hw, ?_⟩
      change (f (f.symm w.1),w.2) = w
      simp
    · rintro ⟨u, hu, rfl⟩
      simpa [vertexRelabel] using hu
  rw [he, Finset.card_map]

omit [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T] [Fintype K] [DecidableEq K] in
theorem loopless_relabel (f : J ≃ K) {E : EdgeSet J T}
    (h : ∀ v, (v,v) ∉ E) (v : Vertex K T) :
    (v,v) ∉ relabelEdges f E := fun hv => h _ ((mem_relabelEdges f E v v).mp hv)

theorem bounded_relabel (f : J ≃ K) {E : EdgeSet J T} {Δ : ℕ} (h : Heat.Bounded Δ E) :
    Heat.Bounded Δ (relabelEdges f E) where
  loopless := loopless_relabel f h.loopless
  indegree v := (indegree_relabel f E v).le.trans (h.indegree _)
  outdegree v := (outdegree_relabel f E v).le.trans (h.outdegree _)

private def copyEmbed (b : B) : Vertex J T ↪ Vertex (B × J) T where
  toFun v := ((b,v.1),v.2)
  inj' := by
    intro u v h
    exact congrArg (fun v : Vertex (B × J) T => (v.1.2,v.2)) h

theorem incoming_card_copies (E : EdgeSet J T) (v : Vertex (B × J) T) :
    (Heat.incoming (copyEdges E) v).card = (Heat.incoming E (v.1.2,v.2)).card := by
  have he : Heat.incoming (copyEdges E) v =
      (Heat.incoming E (v.1.2,v.2)).map (copyEmbed v.1.1) := by
    ext w
    simp only [Heat.mem_incoming, mem_copyEdges_iff, Finset.mem_map]
    constructor
    · rintro ⟨h, hw⟩
      refine ⟨(w.1.2,w.2), hw, ?_⟩
      change ((v.1.1,w.1.2),w.2) = w
      rw [← h]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨rfl, hu⟩
  rw [he, Finset.card_map]

theorem outgoing_card_copies (E : EdgeSet J T) (v : Vertex (B × J) T) :
    (Heat.outgoing (copyEdges E) v).card = (Heat.outgoing E (v.1.2,v.2)).card := by
  have he : Heat.outgoing (copyEdges E) v =
      (Heat.outgoing E (v.1.2,v.2)).map (copyEmbed v.1.1) := by
    ext w
    simp only [Heat.mem_outgoing, mem_copyEdges_iff, Finset.mem_map]
    constructor
    · rintro ⟨h, hw⟩
      refine ⟨(w.1.2,w.2), hw, ?_⟩
      change ((v.1.1,w.1.2),w.2) = w
      rw [h]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨rfl, hu⟩
  rw [he, Finset.card_map]

omit [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T] [DecidableEq B] in
theorem loopless_copies {E : EdgeSet J T}
    (h : ∀ v, (v,v) ∉ E) (v : Vertex (B × J) T) :
    (v,v) ∉ copyEdges E := fun hv => h _ ((mem_copyEdges_iff E v v).mp hv).2

theorem bounded_copies {E : EdgeSet J T} {Δ : ℕ} (h : Heat.Bounded Δ E) :
    Heat.Bounded Δ (copyEdges (B := B) E) where
  loopless := loopless_copies h.loopless
  indegree v := (incoming_card_copies E v).le.trans (h.indegree _)
  outdegree v := (outgoing_card_copies E v).le.trans (h.outdegree _)

/-- The edge filter and the set of destinations count the same outgoing edges. -/
theorem outgoing_card_filter (E : EdgeSet J T) (v : Vertex J T) :
    (E.filter fun f => f.1 = v).card = (Heat.outgoing E v).card := by
  let emb : Vertex J T ↪ Vertex J T × Vertex J T := ⟨fun w => (v,w), by
    intro w z h
    exact congrArg Prod.snd h⟩
  have he : E.filter (fun f => f.1 = v) = (Heat.outgoing E v).map emb := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter, Finset.mem_map, Heat.mem_outgoing]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨j, h, rfl⟩
    · rintro ⟨w, hw, h⟩
      change (v,w) = (i,j) at h
      cases h
      exact ⟨hw, rfl⟩
  rw [he, Finset.card_map]

end Degree

end Networks.GapCore
