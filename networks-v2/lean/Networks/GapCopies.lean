import Networks.GapCore

/-! Disjoint copies preserve the projection witness and the defect per
vertex. This is the projection part of the replication in the gain ceiling
argument. -/

noncomputable section

namespace Networks.GapCore

open Expansion.Projection
open scoped Classical

variable {J T B : Type} [Fintype B] [Fintype J] [Fintype T]

private def vertexEmbed (b : B) : Vertex J T ↪ Vertex (B × J) T where
  toFun v := ((b,v.1),v.2)
  inj' := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    exact Prod.ext (congrArg (fun w : Vertex (B × J) T => w.1.2) h) (congrArg (fun w : Vertex (B × J) T => w.2) h)

private def edgeEmbed (b : B) :
    (Vertex J T × Vertex J T) ↪ (Vertex (B × J) T × Vertex (B × J) T) :=
  (vertexEmbed b).prodMap (vertexEmbed b)

/-- Replicate the graph while retaining each copy's existing orientation. -/
def copyEdges (E : EdgeSet J T) : EdgeSet (B × J) T :=
  Finset.univ.biUnion fun b => E.map (edgeEmbed b)

omit [Fintype B] [Fintype J] [Fintype T] in
private theorem copies_disjoint (E : EdgeSet J T) {b c : B} (hbc : b ≠ c) :
    Disjoint (E.map (edgeEmbed b)) (E.map (edgeEmbed c)) := by
  refine Finset.disjoint_left.mpr fun e hb hc => hbc ?_
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨v,_,he⟩ := Finset.mem_map.mp hc
  exact (congrArg (fun w : Vertex (B × J) T × Vertex (B × J) T => w.1.1.1) he).symm

private def inCopy {n : ℕ} (X : Vertex (B × J) T → Assignment (Fin n)) (b : B) :
    Vertex J T → Assignment (Fin n) := fun v => X (vertexEmbed b v)

theorem defect_copies {n : ℕ} (E : EdgeSet J T) (X : Vertex (B × J) T → Assignment (Fin n)) :
    defect (copyEdges E) X = ∑ b, defect E (inCopy X b) := by
  unfold defect Expansion.loss copyEdges inCopy
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_biUnion (by
    intro b _ c _ hbc
    exact copies_disjoint E hbc)]
  simp [Finset.sum_map, edgeEmbed, vertexEmbed]
  rfl

/-- Soundness keeps its original constant after replication. -/
theorem sound_copies {E : EdgeSet J T} {δ : ℝ} (h : Sound E δ) :
    Sound (copyEdges (B := B) E) δ := by
  intro n hn X
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun b _ => h n hn (inCopy X b))
  rw [← defect_copies] at hs
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  convert hs using 1
  simp only [Vertex,Fintype.card_prod,Nat.cast_mul]
  ring

omit [Fintype J] in
/-- Completeness keeps the same projection dimension and the same rank fraction. -/
theorem perfect_copies {E : EdgeSet J T} (h : Perfect E) :
    Perfect (copyEdges (B := B) E) := by
  obtain ⟨n,hn,P,hr,he⟩ := h
  let X : Vertex (B × J) T → Assignment (Fin n) := fun v => P (v.1.2,v.2)
  refine ⟨n,hn,X,fun v => hr (v.1.2,v.2),?_⟩
  intro e hm
  obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hb
  exact he f hf

omit [Fintype J] in
theorem clique_subset_copies [LinearOrder T] {E : EdgeSet J T}
    (hE : ∀ j, cliqueEdges j ⊆ E) (j : B × J) : cliqueEdges j ⊆ copyEdges E := by
  intro e he
  simp only [cliqueEdges, Expansion.clique, Finset.mem_image] at he
  obtain ⟨p,hp,rfl⟩ := he
  have hi : ((j.2,p.1),(j.2,p.2)) ∈ cliqueEdges j.2 := by
    simp only [cliqueEdges, Expansion.clique, Finset.mem_image]
    exact ⟨p,hp,rfl⟩
  simp only [copyEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨j.1,_,hE j.2 hi,rfl⟩

omit [Fintype J] [Fintype T] in
/-- Copying keeps the number of outgoing edges at each vertex. -/
theorem outdegree_copies (E : EdgeSet J T) (v : Vertex (B × J) T) :
    ((copyEdges E).filter fun f => f.1 = v).card =
      (E.filter fun f => f.1 = (v.1.2,v.2)).card := by
  have he : (copyEdges E).filter (fun f => f.1 = v) =
      (E.filter fun f => f.1 = (v.1.2,v.2)).map (edgeEmbed v.1.1) := by
    ext e
    constructor
    · intro he
      obtain ⟨hb,hv⟩ := Finset.mem_filter.mp he
      obtain ⟨b,_,hbi⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hbi
      have hbv : b = v.1.1 := congrArg (fun w : Vertex (B × J) T => w.1.1) hv
      subst b
      refine Finset.mem_map.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,?_⟩,rfl⟩
      exact congrArg (fun w : Vertex (B × J) T => (w.1.2,w.2)) hv
    · intro he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨hf,hv⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨v.1.1,Finset.mem_univ _,Finset.mem_map.mpr ⟨f,hf,rfl⟩⟩,?_⟩
      change ((v.1.1,f.1.1),f.1.2) = v
      rw [hv]
  rw [he,Finset.card_map]

end Networks.GapCore
