import Networks.RangeRelay
import Networks.ExactTopology

/-! The exact relay has one wiring diagram for each fixed core support. -/

namespace Networks.Range

variable {k : ℕ}

abbrev ExactNode (k : ℕ) := Exact.Node k (Fin k)

/-- Auxiliary gains can vary along with the operating point. Only their
locations in the network matter for this mask. -/
def exactWiring (H₀ : ScalarIC (Fin k)) : Wiring (ExactNode k) where
  source := fun i => ∃ G : Exact.Gains k (Fin k), G.PositiveDyadic ∧
    (Exact.channel H₀ G 1).source i ≠ 0
  internal := fun i j => ∃ G : Exact.Gains k (Fin k), G.PositiveDyadic ∧
    (Exact.channel H₀ G 1).gain i j ≠ 0
  sink := fun i => ∃ G : Exact.Gains k (Fin k), G.PositiveDyadic ∧
    (Exact.channel H₀ G 1).sink i ≠ 0

private theorem fixed_edge {q : ℚ} {P : Exact.Gains k (Fin k) → Prop}
    (G : Exact.Gains k (Fin k)) (hG : G.PositiveDyadic)
    (hs : ∀ F, F.PositiveDyadic → (P F ↔ q ≠ 0))
    (hpos : q ≠ 0 → Exact.PosDyadic q) :
    Edge (∃ F, F.PositiveDyadic ∧ P F) q := by
  constructor
  · rintro ⟨F,hF,h⟩
    exact hpos ((hs F hF).mp h)
  · intro hn
    by_contra he
    exact hn ⟨G,hG,(hs G hG).mpr he⟩

private theorem every_gain_pos (H : ScalarIC (Fin k)) (G : Exact.Gains k (Fin k))
    (hG : G.PositiveDyadic) {g : ℚ} (hg : Exact.PosDyadic g)
    (hH : ∀ i j, H.gain i j ≠ 0 → Exact.PosDyadic (H.gain i j))
    (v u : ExactNode k) (h : Exact.gain H G g v u ≠ 0) :
    Exact.PosDyadic (Exact.gain H G g v u) := by
  by_cases hc : Exact.coreEdge v u
  · cases v <;> cases u <;> try exact hc.elim
    simp only [Exact.coreEdge] at hc
    simp only [Exact.gain, ite_eq_left hc] at h ⊢
    exact hH _ _ h
  by_cases hb : Exact.branchEdge v u
  · cases v <;> cases u <;> try exact hb.elim
    exact hg
  exact Exact.gain_posDyadic H G hG g v u hc hb h

theorem exactWiring_fits (H₀ H : ScalarIC (Fin k)) (G : Exact.Gains k (Fin k))
    (hG : G.PositiveDyadic) {g : ℚ} (hg : Exact.PosDyadic g)
    (hs : ∀ i j, H₀.gain i j = 0 ↔ H.gain i j = 0)
    (hH : ∀ i j, H.gain i j ≠ 0 → Exact.PosDyadic (H.gain i j)) :
    (exactWiring H₀).Fits (Exact.channel H G g) := by
  have hb : (1 : ℚ) = 0 ↔ g = 0 := iff_of_false one_ne_zero hg.1.ne'
  have he (F : Exact.Gains k (Fin k)) (hF : F.PositiveDyadic) :=
    Exact.channel_support H₀ H F G hF hG hb hs
  constructor
  · intro i
    exact fixed_edge G hG (fun F hF => (he F hF).1 i) (Exact.source_posDyadic G hG g i)
  constructor
  · intro i j
    exact fixed_edge G hG (fun F hF => (he F hF).2.1 i j) (every_gain_pos H G hG hg hH i j)
  · intro i
    exact fixed_edge G hG (fun F hF => (he F hF).2.2 i) (Exact.sink_posDyadic G hG g i)

end Networks.Range

