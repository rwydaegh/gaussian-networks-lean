import Networks.CoreLower
import Mathlib.Data.Fin.Tuple.Basic
noncomputable section
namespace Networks.Graph
open Expansion
open scoped Classical
abbrev Count (V : Type) [Fintype V] := Fintype.card V + 1
abbrev Anchor (V : Type) [Fintype V] := Fin (Count V)
abbrev Clique (Q V : Type) [Fintype V] := Unit ⊕ (Anchor V × Q)
abbrev Old (Q V : Type) [Fintype V] := Clique Q V × Anchor V
abbrev Vertex (Q V : Type) [Fintype V] := Old Q V ⊕ Anchor V
variable {Q V : Type} [Fintype Q] [Fintype V]
def slot (V : Type) [Fintype V] (i : V) : Anchor V := (Fintype.equivFin V i).castSucc
def privateAnchor (V : Type) [Fintype V] (t : Anchor V) (i : V) : Anchor V :=
  t.succAbove (Fintype.equivFin V i)
theorem slot_injective : Function.Injective (slot V) := by
  intro i j h
  exact (Fintype.equivFin V).injective (Fin.castSucc_injective _ h)
theorem privateAnchor_ne (t : Anchor V) (i : V) : privateAnchor V t i ≠ t :=
  Fin.succAbove_ne _ _
theorem privateAnchor_injective (t : Anchor V) : Function.Injective (privateAnchor V t) := by
  intro i j h
  exact (Fintype.equivFin V).injective (Fin.succAbove_right_injective h)
def anchorVertex (t : Anchor V) : Old Q V := (.inl (), t)
def questionVertex (t : Anchor V) (c : Q) (s : Anchor V) : Old Q V := (.inr (t,c), s)
def occurrenceVertex (q : V → Q) (t : Anchor V) (i : V) : Old Q V :=
  questionVertex t (q i) (slot V i)
def Filler (q : V → Q) (c : Q) (s : Anchor V) : Prop := ¬ ∃ i, q i = c ∧ slot V i = s
omit [Fintype Q] in
theorem slot_cases (q : V → Q) (c : Q) (s : Anchor V) :
    Filler q c s ∨ ∃ i, q i = c ∧ slot V i = s := by
  classical
  exact (em (∃ i, q i = c ∧ slot V i = s)).symm
/-- The order on clique slots and occurrences fixes each edge orientation. -/
def EdgeRel (q : V → Q) (b : V) (E : Finset (V × V)) (x y : Vertex Q V) : Prop :=
  (∃ j s r, s < r ∧ x = .inl (j,s) ∧ y = .inl (j,r)) ∨
  (∃ t c s, Filler q c s ∧ x = .inl (questionVertex t c s) ∧ y = .inl (anchorVertex t)) ∨
  (∃ t i a, a ≠ t ∧ a ≠ privateAnchor V t i ∧
    x = .inl (occurrenceVertex q t i) ∧ y = .inl (anchorVertex a)) ∨
  (∃ t i j, ((i,j) ∈ E ∨ (j,i) ∈ E) ∧ slot V i < slot V j ∧
    x = .inl (occurrenceVertex q t i) ∧ y = .inl (occurrenceVertex q t j)) ∨
  (∃ t a, a ≠ t ∧ x = .inl (anchorVertex a) ∧ y = .inr t) ∨
  (∃ t s, s ≠ slot V b ∧ x = .inl (questionVertex t (q b) s) ∧ y = .inr t)
def edges (q : V → Q) (b : V) (E : Finset (V × V)) :
    Finset (Vertex Q V × Vertex Q V) := by
  classical
  exact Finset.univ.filter fun e => e.1 ≠ e.2 ∧ EdgeRel q b E e.1 e.2
@[simp] theorem mem_edges (q : V → Q) (b : V) (E : Finset (V × V)) (x y : Vertex Q V) :
    (x,y) ∈ edges q b E ↔ x ≠ y ∧ EdgeRel q b E x y := by classical simp [edges]
theorem loopless (q : V → Q) (b : V) (E : Finset (V × V)) (x : Vertex Q V) :
    (x,x) ∉ edges q b E := by simp
theorem clique_edge (q : V → Q) (b : V) (E : Finset (V × V))
    (j : Clique Q V) (s r : Anchor V) (h : s < r) :
    (.inl (j,s), .inl (j,r)) ∈ edges q b E := by
  apply (mem_edges _ _ _ _ _).mpr
  refine ⟨?_, Or.inl ⟨j,s,r,h,rfl,rfl⟩⟩
  intro he
  exact (ne_of_lt h) (congrArg Prod.snd (Sum.inl.inj he))
theorem filler_edge (q : V → Q) (b : V) (E : Finset (V × V))
    (t : Anchor V) (c : Q) (s : Anchor V) (h : Filler q c s) :
    (.inl (questionVertex t c s), .inl (anchorVertex t)) ∈ edges q b E := by
  apply (mem_edges _ _ _ _ _).mpr
  exact ⟨by simp [questionVertex, anchorVertex], Or.inr (Or.inl ⟨t,c,s,h,rfl,rfl⟩)⟩
theorem occurrence_anchor_edge (q : V → Q) (b : V) (E : Finset (V × V))
    (t : Anchor V) (i : V) (a : Anchor V) (ha : a ≠ t) (hp : a ≠ privateAnchor V t i) :
    (.inl (occurrenceVertex q t i), .inl (anchorVertex a)) ∈ edges q b E := by
  apply (mem_edges _ _ _ _ _).mpr
  exact ⟨by simp [occurrenceVertex, questionVertex, anchorVertex],
    Or.inr (Or.inr (Or.inl ⟨t,i,a,ha,hp,rfl,rfl⟩))⟩
theorem forbidden_edge (q : V → Q) (b : V) (E : Finset (V × V))
    (t : Anchor V) (i j : V) (hE : (i,j) ∈ E ∨ (j,i) ∈ E) (hij : slot V i < slot V j) :
    (.inl (occurrenceVertex q t i), .inl (occurrenceVertex q t j)) ∈ edges q b E := by
  apply (mem_edges _ _ _ _ _).mpr
  refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨t,i,j,hE,hij,rfl,rfl⟩)))⟩
  intro he
  exact (ne_of_lt hij) (congrArg Prod.snd (Sum.inl.inj he))
theorem forbidden_edge_or (q : V → Q) (b : V) (E : Finset (V × V))
    (t : Anchor V) (i j : V) (hE : (i,j) ∈ E) (hne : i ≠ j) :
    (.inl (occurrenceVertex q t i), .inl (occurrenceVertex q t j)) ∈ edges q b E ∨
    (.inl (occurrenceVertex q t j), .inl (occurrenceVertex q t i)) ∈ edges q b E := by
  rcases lt_or_gt_of_ne (fun h => hne (slot_injective h)) with h | h
  · exact Or.inl (forbidden_edge q b E t i j (Or.inl hE) h)
  · exact Or.inr (forbidden_edge q b E t j i (Or.inr hE) h)
theorem readout_anchor_edge (q : V → Q) (b : V) (E : Finset (V × V))
    (t a : Anchor V) (h : a ≠ t) : (.inl (anchorVertex a), .inr t) ∈ edges q b E := by
  apply (mem_edges _ _ _ _ _).mpr
  exact ⟨by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,a,h,rfl,rfl⟩))))⟩
theorem readout_answer_edge (q : V → Q) (b : V) (E : Finset (V × V))
    (t s : Anchor V) (h : s ≠ slot V b) :
    (.inl (questionVertex t (q b) s), .inr t) ∈ edges q b E := by
  apply (mem_edges _ _ _ _ _).mpr
  exact ⟨by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t,s,h,rfl,rfl⟩))))⟩
def layout (q : V → Q) (b : V) (E : Finset (V × V)) :
    CoreScore.Layout (Old Q V) (Clique Q V) (Anchor V) where
  p := id
  covers := Function.surjective_id
  injective := fun _ _ _ h => congrArg Prod.snd h
  edges := edges q b E
  loopless := loopless q b E
  cliques := by
    classical
    intro j e he
    simp only [Projection.cliqueEdges, clique, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    obtain ⟨⟨s,r⟩,h,rfl⟩ := he
    exact clique_edge q b E j s r h
  anchor := .inl ()
  question := fun t => .inr (t,q b)
  answer := fun _ => slot V b
  atAnchor := fun t a h => Or.inl (readout_anchor_edge q b E t a h)
  atAnswer := fun t s h => Or.inl (readout_answer_edge q b E t s h)
end Networks.Graph
