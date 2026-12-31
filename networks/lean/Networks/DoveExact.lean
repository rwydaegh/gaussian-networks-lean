import Networks.DoveContexts

/-! Exact simultaneous Boolean witnesses give exact witnesses for the question test. -/

noncomputable section

namespace Networks.Dove.Contexts

open Capacity.Edge Expansion.Projection

variable {V C O : Type}

/-- The affirmative outcome is the named projection and the negative outcome is its complement. -/
def binaryAssignment {n : ℕ} (X : V → Assignment (Fin n)) (v : V) :
    Bool → Assignment (Fin n)
  | true => X v
  | false => ⟨1 - (X v).val, complement_projection _ (X v).property⟩

private theorem binaryAssignment_orthogonal {n : ℕ} (X : V → Assignment (Fin n))
    (v : V) (a b : Bool) (hab : a ≠ b) :
    (binaryAssignment X v a).val * (binaryAssignment X v b).val = 0 := by
  cases a <;> cases b
  · exact (hab rfl).elim
  · simp [binaryAssignment, sub_mul, (X v).property.2]
  · simp [binaryAssignment, mul_sub, (X v).property.2]
  · exact (hab rfl).elim

variable [Fintype V] [Fintype C] [Fintype O]

/-- Assignments to the named projections and the joint occurrences of a context system. -/
structure ExactWitness (D : Contexts V C O) (n : ℕ) where
  X : V → Assignment (Fin n)
  Y : O → Assignment (Fin n)
  joint_partition : ∀ c, (∑ o ∈ D.fibre c, (Y o).val) = 1
  joint_orthogonal : ∀ a b, D.context a = D.context b → a ≠ b → (Y a).val * (Y b).val = 0
  inconsistent_zero : ∀ v b o, D.inconsistent v b o →
    (binaryAssignment X v b).val * (Y o).val = 0

namespace ExactWitness

variable {D : Contexts V C O} {n : ℕ} (W : ExactWitness D n)

/-- Use the binary projections and their complements alongside the joint outcomes. -/
def assignment : Occ V O → Assignment (Fin n)
  | .inl (v, b) => binaryAssignment W.X v b
  | .inr o => W.Y o

theorem assignment_partition (q : V ⊕ C) :
    (∑ i ∈ D.test.occurrences q, (W.assignment i).val) = 1 := by
  cases q with
  | inl v =>
    rw [D.binary_sum]
    change (W.X v).val + (1 - (W.X v).val) = 1
    abel_nf
  | inr c =>
    rw [D.joint_sum]
    exact W.joint_partition c

theorem assignment_forbidden_product (e : Occ V O × Occ V O) (he : e ∈ D.test.forbidden) :
    (W.assignment e.1).val * (W.assignment e.2).val = 0 := by
  obtain ⟨a, b⟩ := e
  obtain ⟨hne, h | h⟩ := (D.mem_forbidden a b).mp he
  · rcases a with ⟨v, t⟩ | a <;> rcases b with ⟨w, s⟩ | b
    · have hEq : v = w := Sum.inl.inj h
      subst w
      exact binaryAssignment_orthogonal W.X v t s (fun hts => hne (by rw [hts]))
    · simp [Contexts.question] at h
    · simp [Contexts.question] at h
    · exact W.joint_orthogonal a b (Sum.inr.inj h) (fun hab => hne (congrArg Sum.inr hab))
  · rcases a with ⟨v, t⟩ | a <;> rcases b with ⟨w, s⟩ | b
    · exact h.elim
    · exact W.inconsistent_zero v t b h
    · exact h.elim
    · exact h.elim

theorem assignment_forbidden (e : Occ V O × Occ V O) (he : e ∈ D.test.forbidden) :
    overlap (W.assignment e.1) (W.assignment e.2) = 0 := by
  rw [overlap, W.assignment_forbidden_product e he]
  simp [tau]

@[simp] theorem assignment_rank : rank (W.assignment D.test.answer) = rank (W.X D.reward) := rfl

end ExactWitness

/-- Approximating the named reward with exact context witnesses yields the test's exact approach. -/
theorem exactApproaches_of_witnesses (D : Contexts V C O) {u : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ W : ExactWitness D n,
      |rank (W.X D.reward) - u| < ε) : D.test.ExactApproaches u := by
  intro ε hε
  obtain ⟨n, hn, W, hclose⟩ := h ε hε
  exact ⟨n, hn, W.assignment, W.assignment_partition, W.assignment_forbidden,
    by simpa only [W.assignment_rank] using hclose⟩

#print axioms exactApproaches_of_witnesses

end Networks.Dove.Contexts
