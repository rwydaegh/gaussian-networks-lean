import Networks.GameEffective
import Networks.PackingGap
import Networks.PackingTheorem

/-! Effective bounded-degree graphs with an attained high case and a
uniform, dimension-independent low case. -/

namespace Networks.Packing

/-- The checked game reduction uses sixteen answers and a palette of
thirty-two colours. There are 33 slots and 34 cliques per question.
The size and all edges can be computed without solving the halting test. -/
theorem effective_graph :
    ∃ n : ℕ → ℕ, Computable n ∧ (∀ e, 0 < n e) ∧
    ∃ E : ∀ e, GapCore.EdgeSet (Clique (Fin (n e)) 32) (Slot 32),
      Nonempty (GraphAccess E) ∧
      (∀ e, Fintype.card (Old (Fin (n e)) 32) = n e * (33 * 34)) ∧
      (∀ e j, GapCore.cliqueEdges j ⊆ E e) ∧
      (∀ e, Heat.Bounded (14 * 34 * 33) (E e)) ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ e, Halts e → GapCore.Perfect (E e)) ∧
        (∀ e, ¬ Halts e → GapCore.Sound (E e) δ) := by
  obtain ⟨G⟩ := Game.effective
  refine ⟨G.count,G.access.count_comp,G.positive,fun e => (G.tests e).oldEdges,
    ⟨G.access.graph⟩,?_,fun e => (G.tests e).oldEdges_clique,
    fun e => (G.tests e).bounded (G.degree e),graph_family G⟩
  intro e
  rw [old_card,Fintype.card_fin]

end Networks.Packing
