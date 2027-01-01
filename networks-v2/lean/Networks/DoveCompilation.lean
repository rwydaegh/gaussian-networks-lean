import Networks.DoveAssembleRow
import Networks.DoveInstances

/-! A common finite question test for every exact model of a finite rational
projection presentation. The construction is existential and need not be
computable. It preserves all original normalized projection ranks at once. -/

namespace Networks.Dove

noncomputable section

open Capacity.Edge Expansion.Projection

namespace Presentation

variable {A L Z : Type} [Fintype A] [Fintype L] (P : Presentation A L Z)

/-- A bound for the joint question arities. The extra outcome in each
union question represents the complement of the union. -/
def arity : ℕ :=
  4 + Finset.univ.sup fun l : L => Fintype.card (Bits (P.linear l).padding.k) + 1

omit [Fintype A] in
theorem arity_four : 4 ≤ P.arity := Nat.le_add_right _ _

omit [Fintype A] in
theorem arity_le (l : L) : Fintype.card (Bits (P.linear l).padding.k) + 1 ≤ P.arity :=
  (Finset.le_sup (f := fun l : L => Fintype.card (Bits (P.linear l).padding.k) + 1)
    (Finset.mem_univ l)).trans (Nat.le_add_left _ _)

/-- The same finite catalogue serves all instances and all rows. -/
abbrev contexts := P.family.catalog P.arity (P.label P.reward)

theorem connects_slot (s : Option (Option A)) : P.contexts.Connects P.label (.inl s) s := by
  have hn : 1 ≤ P.arity := le_trans (by decide : 1 ≤ 4) P.arity_four
  rcases s with _ | (_ | a)
  · apply P.family.forces P.arity (P.label P.reward) hn (.inl none) false
    intro i
    simp [Linear.slotEval]
  · apply P.family.forces P.arity (P.label P.reward) hn (.inl (some none)) true
    intro i
    simp [Linear.slotEval]
  · rfl

theorem row_wiring (l : L) : Nonempty (P.contexts.RowWiring P.label (P.linear l)) := by
  let p := (P.linear l).padding
  let term (u : Bits p.k) : P.Name := .inl (p.terms u)
  let aux (a : Aux p.k) : P.Name := .inr ⟨l,a⟩
  obtain ⟨W, hj, ht⟩ := P.family.signed_wire P.arity (P.label P.reward) P.arity_four
    (P.arity_le l) p.j term aux (P.data l) (fun i a => P.family_aux i l a)
  refine ⟨⟨W, hj, ?_⟩⟩
  intro u
  rw [ht]
  exact P.connects_slot (p.terms u)

def wiring : Wiring P P.contexts where
  name := P.label
  reward := rfl
  linear l := Classical.choice (P.row_wiring l)
  zero z := P.family.separates P.arity (P.label P.reward) P.arity_four _ _ _
    (fun i => P.family_zero i z)

/-- The catalogue chooses its joint measurements independently for each
instance and question. Its binary projections are the common amplification. -/
def witness (i : P.Instance) : Contexts.ExactWitness P.contexts (P.size i) :=
  P.family.exact P.arity (P.label P.reward) i

theorem witness_rank (i : P.Instance) (a : A) :
    rank ((P.witness i).X (P.label a)) = tau (i.X a) := by
  unfold rank witness
  rw [Family.exact_val]
  exact P.family_tau i a

theorem extends_contexts : P.Extends P.contexts := by
  intro d hd X hx
  let i : P.Instance := ⟨d,hd,X,hx⟩
  exact ⟨P.size i, P.size_pos i, P.witness i, P.witness_rank i P.reward⟩

end Presentation

namespace System

variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq V] (S : System V J)

/-- The finite question test is chosen from the system alone. -/
abbrev compiled := S.presentation.contexts.test

theorem compiled_sound {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v) :
    ∃ K : ℝ, 0 ≤ K ∧ S.compiled.Sound (v/3) K :=
  S.question_sound_of_wiring _ S.presentation.wiring hv hs

theorem compiled_exact {v : ℝ} (ha : S.Approaches v) :
    S.compiled.ExactApproaches (v/3) :=
  S.presentation.extends_contexts.approaches (S.presentation_approaches ha)

/-- Scalar matrix equations give finite questions, with the same factor
one third in the quadratic upper bound and in the exact witnesses. -/
theorem compile {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v) (ha : S.Approaches v) :
    ∃ K : ℝ, 0 ≤ K ∧ S.compiled.Sound (v/3) K ∧ S.compiled.ExactApproaches (v/3) :=
  S.question_test _ S.presentation.wiring S.presentation.extends_contexts hv hs ha

#print axioms compile

end System
end
end Networks.Dove
