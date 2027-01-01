import Networks.PackingRecovery
import Networks.PackingOrdinary
import Networks.PackingLift
import Networks.PackingDegree
import Networks.PackingEffective
import Networks.GameFamily
import Networks.HeatInterface

/-! A uniform gap for the graphs with no selected answers. The test family
determines each graph and its adjacency algorithm before either case of the
halting dichotomy is considered. -/

noncomputable section
namespace Networks.Packing

open Expansion.Projection

/-- A positive test loss per question forces a positive defect per vertex.
The new constant depends only on the input gap, palette and degree. -/
theorem gap (k d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Q : Type} [Fintype Q] {A : Q → Type}
      [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)] (S : Test Q A k), S.Degree d →
      (∀ n : ℕ, 0 < n → ∀ F : ∀ x, A x → Assignment (Fin n), PVM F →
        c * (Fintype.card Q : ℝ) ≤ S.loss F) →
      GapCore.Sound S.oldEdges δ := by
  obtain ⟨C,hC,hrec⟩ := recovery k d
  let m := ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨(c / C) / m, by positivity, ?_⟩
  intro Q _ A _ _ S hd hgap n hn X
  obtain ⟨F,hF,hl,_⟩ := hrec S S.noReadouts hd hn (Test.bare X)
  rw [S.residual_bare X] at hl
  have hcard : (Fintype.card (GapCore.Vertex (Clique Q k) (Slot k)) : ℝ) =
      (Fintype.card Q : ℝ) * m := by
    simp only [GapCore.Vertex, Clique, Slot, Fintype.card_prod, Fintype.card_option,
      Fintype.card_fin, Nat.cast_mul, m, mul_assoc]
  rw [hcard, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hm.ne', div_mul_eq_mul_div]
  exact (div_le_iff₀ hC).mpr ((hgap n hn F hF).trans (hl.trans_eq (mul_comm _ _)))

private theorem bounded_of_counts {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (E : Finset (V × V)) (h : ∀ i, (i,i) ∉ E)
    (ho : ∀ i, (E.filter fun e => e.1 = i).card ≤ d)
    (hi : ∀ i, (E.filter fun e => e.2 = i).card ≤ d) : Heat.Bounded d E := by
  refine ⟨h, ?_, ?_⟩
  · intro i
    have hs : Heat.incoming E i ⊆ (E.filter fun e => e.2 = i).image Prod.fst := by
      intro j hj
      exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_filter.mpr ⟨Heat.mem_incoming.mp hj,rfl⟩,rfl⟩
    exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (hi i))
  · intro i
    have hs : Heat.outgoing E i ⊆ (E.filter fun e => e.1 = i).image Prod.snd := by
      intro j hj
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Heat.mem_outgoing.mp hj,rfl⟩,rfl⟩
    exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (ho i))

theorem Test.bounded {Q : Type} [Fintype Q] [DecidableEq Q] {A : Q → Type}
    {k d : ℕ} (S : Test Q A k) (hd : S.Degree d) :
    Heat.Bounded ((d+1)*(k+2)*(k+1)) S.oldEdges := by
  obtain ⟨ho,hi⟩ := S.oldEdges_degree hd
  refine bounded_of_counts _ S.oldEdges_loopless ?_ ?_
  · intro i
    convert ho i using 3
  · intro i
    convert hi i using 3

/-- The gap and the degree bounds hold at the same fixed number of slots.
The corresponding adjacency algorithm is `G.access.graph`. -/
theorem graph_family (G : Game.Family) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ e, Halts e → GapCore.Perfect (G.tests e).oldEdges) ∧
      (∀ e, ¬ Halts e → GapCore.Sound (G.tests e).oldEdges δ) := by
  obtain ⟨δ,hδ,hlow⟩ := gap 32 13 G.gap_pos
  refine ⟨δ,hδ,?_,?_⟩
  · intro e he
    obtain ⟨n,hn,F,hF,hz⟩ := G.yes e he
    exact (G.tests e).lift_old hn F hF hz
  · intro e he
    apply hlow (G.tests e) (G.degree e)
    rw [Fintype.card_fin]
    exact G.no e he

end Networks.Packing
