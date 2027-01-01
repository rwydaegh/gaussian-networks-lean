import Networks.PriceGapInterference
import Networks.PriceWindow

/-! Common physical parameters for the projection-gap family. -/

noncomputable section

namespace Networks.PriceGap

open GapCore Lupin

/-- All constants are fixed before the graph. The margin for the cut
witness is secured before the weak links are chosen. The rank advantage
is then chosen smaller than a third of the retained edge price. -/
theorem exists_data (h : Heat.Comparison) {L : ℕ} (hL : 1 < L) (D : ℕ) :
    Nonempty (Data L D) := by
  have hS : 1 < Fintype.card (Fin L) := by simpa using hL
  let T : ℝ := 1 / 100
  have hT : 0 < T := by norm_num [T]
  obtain ⟨δ,hδ,hm⟩ := exists_margin_radius hS hT D
  obtain ⟨l,κ,K,hl,ht,hξ,hr,hw,he,hκ,hK,hwin⟩ :=
    Price.exists_window_lt h (D + 1) (by omega) hT (le_refl _) hδ
  obtain ⟨hx,hx'⟩ := rank_open hS false
  obtain ⟨p,hp,hη,hη',ha,hb⟩ := exists_draft_calibration l hl hx hx' hT (le_refl _)
    (show 0 < κ / 3 by positivity)
  have hu := links_unit hS hl hξ hp
  refine ⟨⟨links l p,Price.slope l p (slotRank (Fin L) false),κ,K,
    hη,?_,hK,rate_bounds hS hl hp,⟨hr,hw,he,ha,hb⟩,hu,?_,?_⟩⟩
  · unfold Price.slope
    linarith only [hη']
  · intro J _ _ E hE
    have hE' : Heat.Bounded (D + 1) E := ⟨hE.loopless,
      fun i => Nat.le_succ_of_le (hE.indegree i), fun i => Nat.le_succ_of_le (hE.outdegree i)⟩
    intro n hn
    exact finiteComparison_of_window hS E hE' hwin hp hn
  · intro J _ _ E hE
    exact cutMargins_of_radius E hE hl hp hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2
      (hm _ hl.t_pos ht)

end Networks.PriceGap

