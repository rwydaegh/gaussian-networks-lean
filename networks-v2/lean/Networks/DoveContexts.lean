import Networks.DoveQuotientGraph
import Networks.DoveCorners

/-! Simultaneous Boolean questions. Each named variable has one binary
question. Joint outcomes are disjoint occurrences, so comparison with a
binary occurrence cannot create a loop, even when a variable is repeated. -/

namespace Networks.Dove

open Graph Expansion.Projection
noncomputable section

structure Contexts (V C O : Type) where
  reward : V
  context : O → C
  inconsistent : V → Bool → O → Prop

namespace Contexts

variable {V C O : Type} [Fintype V] [Fintype C] [Fintype O]
variable (D : Contexts V C O)

abbrev Occ (V O : Type) := (V × Bool) ⊕ O

def question : Occ V O → V ⊕ C := Sum.map Prod.fst D.context

def clash : Occ V O → Occ V O → Prop
  | .inl (v,b), .inr o => D.inconsistent v b o
  | _, _ => False

def test : QuestionTest (V ⊕ C) (Occ V O) := by
  classical
  exact {
    question := D.question
    answer := .inl (D.reward, true)
    forbidden := Finset.univ.filter fun p =>
      p.1 ≠ p.2 ∧ (D.question p.1 = D.question p.2 ∨ D.clash p.1 p.2)
    loopless := by simp
    within := by
      intro i j h hne
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Or.inl h⟩) }

theorem mem_forbidden (a b : Occ V O) :
    (a,b) ∈ D.test.forbidden ↔ a ≠ b ∧ (D.question a = D.question b ∨ D.clash a b) := by
  classical
  simp [test]

def fibre (c : C) : Finset O := by
  classical
  exact Finset.univ.filter fun o => D.context o = c

theorem binary_sum {R : Type*} [AddCommMonoid R] (f : Occ V O → R) (v : V) :
    ∑ i ∈ D.test.occurrences (.inl v), f i = f (.inl (v,true)) + f (.inl (v,false)) := by
  classical
  have he : D.test.occurrences (.inl v) =
      {Sum.inl (v,true),Sum.inl (v,false)} := by
    ext i
    rw [QuestionTest.mem_occurrences]
    change D.question i = _ ↔ _
    rcases i with ⟨a,b⟩ | o
    · cases b <;> simp [question]
    · simp [question]
  rw [he]
  simp

theorem joint_sum {R : Type*} [AddCommMonoid R] (f : Occ V O → R) (c : C) :
    ∑ i ∈ D.test.occurrences (.inr c), f i = ∑ o ∈ D.fibre c, f (.inr o) := by
  classical
  have he : D.test.occurrences (.inr c) = (D.fibre c).image Sum.inr := by
    ext i
    rw [QuestionTest.mem_occurrences]
    change D.question i = _ ↔ _
    cases i <;> simp [question, fibre]
  rw [he, Finset.sum_image Sum.inr_injective.injOn]

variable {I : Type} {n : I → ℕ} (F : ∀ i, Occ V O → Assignment (Fin (n i)))

theorem binary (v : V) :
    graphProjection D.test F (.inl (v,true)) + graphProjection D.test F (.inl (v,false)) = 1 :=
  (D.binary_sum _ v).symm.trans (graphProjection_partition D.test F (.inl v))

theorem joint (c : C) :
    ∑ o ∈ D.fibre c, graphProjection D.test F (.inr o) = 1 :=
  (D.joint_sum _ c).symm.trans (graphProjection_partition D.test F (.inr c))

theorem inconsistent_zero (v : V) (b : Bool) (o : O) (h : D.inconsistent v b o) :
    graphProjection D.test F (.inl (v,b)) * graphProjection D.test F (.inr o) = 0 :=
  graphProjection_forbidden D.test F (.inl (v,b), .inr o)
    ((D.mem_forbidden _ _).mpr ⟨by simp, Or.inr h⟩)

theorem joint_orthogonal (a b : O) (hc : D.context a = D.context b) (hne : a ≠ b) :
    graphProjection D.test F (.inr a) * graphProjection D.test F (.inr b) = 0 :=
  graphProjection_forbidden D.test F (.inr a, .inr b)
    ((D.mem_forbidden _ _).mpr ⟨by simp [hne], Or.inl (congrArg Sum.inr hc)⟩)

/-- The affirmative projection acts on each joint outcome as its prescribed bit. -/
theorem read_bit (v : V) (o : O) (b : Bool) (h : D.inconsistent v (!b) o) :
    graphProjection D.test F (.inl (v,true)) * graphProjection D.test F (.inr o) =
      if b then graphProjection D.test F (.inr o) else 0 := by
  cases b
  · exact D.inconsistent_zero F v true o h
  · have hh := congrArg (fun x => x * graphProjection D.test F (.inr o)) (D.binary F v)
    rw [add_mul, D.inconsistent_zero F v false o h, add_zero, one_mul] at hh
    exact hh

end Contexts
end
end Networks.Dove
