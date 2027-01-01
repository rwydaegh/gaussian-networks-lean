import Networks.GapSelected
import Networks.PackingGap
import Networks.PackingEffective

/-! From the constant-answer effective question tests to the fully numbered
family used by the physical network construction. -/

noncomputable section

namespace Networks.GapSelected

open GapCore

/-- The palette has thirty-two colors, hence thirty-three clique slots. -/
theorem hardFamily_of_game (G : Game.Family) : Nonempty (HardFamily 33 ((13+1)*(32+2)*(32+1))) := by
  obtain ⟨δ,hδ,hi,lo⟩ := Packing.graph_family G
  let E := fun e => (G.tests e).oldEdges
  refine ⟨⟨GapGraphLink.count 33 G.count, GapGraphLink.count_computable 33 G.access.count_comp,
    GapGraphLink.count_pos 33 G.positive, GapGraphLink.edges E,
    GapGraphLink.graphAccess G.access.graph, ?_, ?_, δ, hδ, ?_, ?_⟩⟩
  · intro e j
    exact GapGraphLink.cliques ((G.tests e).oldEdges_clique) j
  · intro e
    exact GapGraphLink.bounded ((G.tests e).bounded (G.degree e))
  · intro e he
    exact GapGraphLink.perfect (hi e he)
  · intro e he
    exact GapGraphLink.sound (lo e he)

end Networks.GapSelected

#print axioms Networks.GapSelected.hardFamily_of_game
