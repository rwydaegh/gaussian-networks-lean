import Networks.PackingBase
import Networks.PackingLiftBlocks

/-! Block witnesses for the ordinary cliques and the selected answers. -/

noncomputable section

namespace Networks.Packing.Lift

open Expansion.Projection
open Graph (blocks rank_blocks blocks_overlap rank_supported zeroAssignment oneAssignment
  rank_oneAssignment transport rank_transport overlap_transport)

variable {Q R : Type} {A : Q → Type} {k n : ℕ}

def single (t : Slot k) (P : Assignment (Fin n)) (u : Slot k) :=
  if u = t then P else zeroAssignment

theorem single_right (P : Slot k → Assignment (Fin n)) (t : Slot k)
    (B : Assignment (Fin n)) (h : (P t).val * B.val = 0) :
    overlap (blocks P) (blocks (single t B)) = 0 := by
  apply blocks_overlap
  intro u
  by_cases hu : u = t
  · subst u
    simpa [single] using h
  · simp [single, hu, zeroAssignment]

theorem single_disjoint (t u : Slot k) (P B : Assignment (Fin n)) (h : t ≠ u) :
    overlap (blocks (single t P)) (blocks (single u B)) = 0 := by
  apply single_right
  simp [single, Ne.symm h, zeroAssignment]

variable (S : Test Q A k) (b : R → (x : Q) × A x) (F : ∀ x, A x → Assignment (Fin n))

def family : Vertex Q R k → Slot k → Assignment (Fin n)
  | .inl ((_, none), s) => single s oneAssignment
  | .inl ((x, some t), s) => parts (pad (S.color x) (F x)) t s
  | .inr (t,j) => single t (F (b j).1 (b j).2)

abbrev dim (n k : ℕ) := Fintype.card (Fin n × Slot k)

/-- All vertices act on one copy of the same real coordinate space. -/
def witness (v : Vertex Q R k) : Assignment (Fin (dim n k)) :=
  transport (Fintype.equivFin (Fin n × Slot k)) (blocks (family S b F v))

theorem witness_overlap (v w : Vertex Q R k) :
    overlap (witness S b F v) (witness S b F w) =
      overlap (blocks (family S b F v)) (blocks (family S b F w)) :=
  overlap_transport _ _ _

theorem readout_rank (t : Slot k) (j : R) :
    rank (witness S b F (.inr (t,j))) =
      rank (F (b j).1 (b j).2) / ((k+1 : ℕ) : ℝ) := by
  rw [witness, rank_transport]
  change rank (Graph.supported t (F (b j).1 (b j).2)) = _
  rw [rank_supported, show Fintype.card (Slot k) = k+1 from Fintype.card_fin _]

theorem filler_overlap (x : Q) (t s : Slot k) (h : S.Filler x s) :
    overlap (witness S b F (.inl (copy x t s))) (witness S b F (.inl (anchor x t))) = 0 := by
  rw [witness_overlap]
  apply single_right
  change (parts (pad (S.color x) (F x)) t s t).val * oneAssignment.val = 0
  cases s using Fin.lastCases with
  | last => simp [zeroAssignment]
  | cast i =>
    have hi : i ∉ Set.range (S.color x) := by
      rintro ⟨a,rfl⟩
      exact h ⟨a,rfl⟩
    rw [regular_common, pad_zero _ _ hi]
    simp [zeroAssignment]

theorem private_overlap (x : Q) (t : Slot k) (a : A x) (u : Slot k)
    (hut : u ≠ t) (hu : u ≠ t.succAbove (S.color x a)) :
    overlap (witness S b F (.inl (S.answer x t a)))
      (witness S b F (.inl (anchor x u))) = 0 := by
  rw [witness_overlap]
  apply single_right
  change (parts (pad (S.color x) (F x)) t (S.color x a).castSucc u).val * oneAssignment.val = 0
  rw [regular_off _ _ _ _ hut hu]
  simp [zeroAssignment]

theorem anchor_overlap (x y : Q) (t u : Slot k) (hne : t ≠ u) :
    overlap (witness S b F (.inl (anchor x t))) (witness S b F (.inl (anchor y u))) = 0 := by
  rw [witness_overlap]
  exact single_disjoint t u oneAssignment oneAssignment hne

theorem forbidden_overlap (x y : Q) (t : Slot k) (a : A x) (c : A y)
    (hxy : (x,y) ∈ S.H) (hac : (a,c) ∈ S.forbidden x y) :
    overlap (witness S b F (.inl (S.answer x t a))) (witness S b F (.inl (S.answer y t c))) =
      overlap (F x a) (F y c) / ((k+1 : ℕ) : ℝ) := by
  rw [witness_overlap]
  have h := parts_overlap (pad (S.color x) (F x)) t (pad (S.color y) (F y))
    _ _ (S.distinct x y hxy a c hac)
  rw [pad_apply _ _ (S.injective x), pad_apply _ _ (S.injective y)] at h
  exact h

theorem readout_anchor (t : Slot k) (j : R) (u : Slot k) (hne : u ≠ t) :
    overlap (witness S b F (.inl (anchor (b j).1 u))) (witness S b F (.inr (t,j))) = 0 := by
  rw [witness_overlap]
  exact single_disjoint u t oneAssignment (F (b j).1 (b j).2) hne

variable [∀ x, Fintype (A x)] (h : PVM F)
include h

theorem ordinary_rank [Nonempty (Fin n)] (v : Old Q k) :
    rank (witness S b F (.inl v)) = 1 / ((k+1 : ℕ) : ℝ) := by
  rw [witness, rank_transport]
  rcases v with ⟨⟨x, _ | t⟩,s⟩
  · change rank (Graph.supported s (oneAssignment : Assignment (Fin n))) = _
    rw [rank_supported, rank_oneAssignment, show Fintype.card (Slot k) = k+1 from Fintype.card_fin _]
  · rw [rank_blocks]
    simp only [family, parts_rank _ _ (pad_total _ _ (S.injective x) (h.1 x)), Slot,
      Fintype.card_fin]

theorem clique_overlap (j : Clique Q k) (s r : Slot k) (hne : s ≠ r) :
    overlap (witness S b F (.inl (j,s))) (witness S b F (.inl (j,r))) = 0 := by
  rcases j with ⟨x, _ | t⟩
  · exact anchor_overlap S b F x x s r hne
  · rw [witness_overlap]
    exact blocks_overlap _ _ (parts_orthogonal (pad (S.color x) (F x)) t
      (pad_orthogonal _ _ (S.injective x) (h.2 x)) s r hne)

theorem readout_copy (t : Slot k) (j : R) (s : Slot k)
    (hne : s ≠ (S.color (b j).1 (b j).2).castSucc) :
    overlap (witness S b F (.inl (copy (b j).1 t s))) (witness S b F (.inr (t,j))) = 0 := by
  rw [witness_overlap]
  apply single_right
  have ho := parts_orthogonal (pad (S.color (b j).1) (F (b j).1)) t
    (pad_orthogonal _ _ (S.injective (b j).1) (h.2 (b j).1)) s _ hne t
  rw [regular_common, pad_apply _ _ (S.injective (b j).1)] at ho
  exact ho

theorem clique_total [Nonempty (Fin n)] (j : Clique Q k) :
    (∑ s, (witness S b F (.inl (j,s))).val) = 1 := by
  let : Nonempty (Fin (dim n k)) := ⟨⟨0,Fintype.card_pos⟩⟩
  exact sum_one (fun s => witness S b F (.inl (j,s)))
    (fun s => ordinary_rank S b F h (j,s)) (clique_overlap S b F h j)

end Networks.Packing.Lift
