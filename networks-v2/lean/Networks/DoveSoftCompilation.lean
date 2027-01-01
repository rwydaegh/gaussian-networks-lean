import Networks.DoveSoftAssembly
import Networks.DoveSoftInstances
import Networks.DoveCompilation

/-! A fixed finite catalogue for arbitrary small residuals. The auxiliary
questions are exact partitions. Comparison errors vanish with the input
tolerance even when the presentation has no exact model. -/
noncomputable section

namespace Networks.Dove.Presentation

open Capacity.Edge Expansion.Projection

variable {A L Z : Type} [Fintype A] [Fintype L] (P : Presentation A L Z)

abbrev softContexts := P.softFamily.catalog P.arity (P.label P.reward)

theorem soft_connects (s : Option (Option A)) :
    P.softContexts.Connects P.label (.inl s) s := by
  have hn : 1 ≤ P.arity := le_trans (by decide : 1 ≤ 4) P.arity_four
  rcases s with _ | (_ | a)
  · apply P.softFamily.forces P.arity (P.label P.reward) hn (.inl none) false
    intro i
    simp [Linear.slotEval]
  · apply P.softFamily.forces P.arity (P.label P.reward) hn (.inl (some none)) true
    intro i
    simp [Linear.slotEval]
  · rfl

theorem soft_row (l : L) : Nonempty (P.softContexts.RowWiring P.label (P.linear l)) := by
  let p := (P.linear l).padding
  let term (u : Bits p.k) : P.Name := .inl (p.terms u)
  let aux (a : Aux p.k) : P.Name := .inr ⟨l,a⟩
  obtain ⟨W, hj, ht⟩ := P.softFamily.signed_wire P.arity (P.label P.reward) P.arity_four
    (P.arity_le l) p.j term aux (P.softData l) (fun i a => P.softFamily_aux i l a)
  refine ⟨⟨W, hj, ?_⟩⟩
  intro u
  rw [ht]
  exact P.soft_connects (p.terms u)

def softWiring : Wiring P P.softContexts where
  name := P.label
  reward := rfl
  linear l := Classical.choice (P.soft_row l)
  zero z := P.softFamily.separates P.arity (P.label P.reward) P.arity_four _ _ _ (by
    intro i
    rw [P.softFamily_zero i z]
    simpa [sqNorm, tau] using P.softFamily.nonneg i)

/-- The graph quotient implements the entire presentation simultaneously. -/
theorem soft_model :
    P.Models (fun a => P.softContexts.quotientPositive P.softContexts.trials (P.label a)) :=
  ⟨fun _ => ⟨graphProjection_star _ _ _, graphProjection_mul_self _ _ _⟩,
    fun l => P.softContexts.row_zero P.softContexts.trials P.label _ (P.softWiring.linear l),
    fun z => P.softContexts.separated_zero P.softContexts.trials (P.softWiring.zero z)⟩

abbrev softAnswer (a : A) : Contexts.Occ P.Name (P.softFamily.Outcome P.arity) :=
  .inl (P.label a,true)

abbrev softWitness (i : P.SoftInstance) :=
  P.softFamily.assignment P.arity (P.label P.reward) i

omit [Fintype A] in
theorem soft_rank (i : P.SoftInstance) (a : A) :
    rank (P.softWitness i (P.softAnswer a)) = tau (i.X a) :=
  P.softFamily_tau i a

def budget : ℝ := (P.softContexts.test.forbidden.card : ℝ) * P.factor

theorem budget_nonneg : 0 ≤ P.budget := mul_nonneg (Nat.cast_nonneg _) P.factor_nonneg

theorem soft_defect (i : P.SoftInstance) :
    P.softContexts.test.defect (P.softWitness i) ≤ P.budget * i.t^2 := by
  rw [budget, mul_assoc]
  exact P.softFamily.assignment_defect _ _ i

#print axioms soft_model
#print axioms soft_defect
end Networks.Dove.Presentation
