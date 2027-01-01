import Networks.PackingLiftWitness
import Networks.PackingEdgeLoss
import Networks.GapCore

/-! The forward packing lemma for an arbitrary real projective measurement. -/

noncomputable section

namespace Networks.Packing.Test

open Expansion.Projection

variable {Q R : Type} {A : Q → Type} {k n : ℕ}
  [Fintype Q] [Fintype R] [∀ x, Fintype (A x)]

/-- One lifted measurement simultaneously realizes all ordinary ranks, the
selected ranks divided over the copies, and the original total loss. -/
theorem lift (S : Test Q A k) (b : R → (x : Q) × A x) (hn : 0 < n)
    (F : ∀ x, A x → Assignment (Fin n)) (h : PVM F) :
    ∃ d : ℕ, 0 < d ∧ ∃ Y : Vertex Q R k → Assignment (Fin d),
      (∀ v, rank (Y (.inl v)) = 1 / ((k+1 : ℕ) : ℝ)) ∧
      (∀ t j, rank (Y (.inr (t,j))) = rank (F (b j).1 (b j).2) / ((k+1 : ℕ) : ℝ)) ∧
      (∀ c, (∑ s, (Y (.inl (c,s))).val) = 1) ∧
      Expansion.loss (S.edges b) overlap Y = S.loss F := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨Lift.dim n k, Fintype.card_pos, Lift.witness S b F,
    Lift.ordinary_rank S b F h, Lift.readout_rank S b F, Lift.clique_total S b F h, ?_⟩
  exact S.loss_lift b F (Lift.witness S b F)
    (fun j s r hlt => Lift.clique_overlap S b F h j s r hlt.ne)
    (Lift.filler_overlap S b F) (Lift.private_overlap S b F)
    (fun x y t u _ => Lift.anchor_overlap S b F x y t u)
    (Lift.forbidden_overlap S b F) (Lift.readout_anchor S b F) (Lift.readout_copy S b F h)

/-- The packing identity in the normalization of the full residual. -/
theorem lift_residual (S : Test Q A k) (b : R → (x : Q) × A x) (hn : 0 < n)
    (F : ∀ x, A x → Assignment (Fin n)) (h : PVM F) :
    ∃ d : ℕ, 0 < d ∧ ∃ Y : Vertex Q R k → Assignment (Fin d),
      Expansion.Projection.residual id (S.edges b) Y = S.loss F ∧
      (∀ v, rank (Y (.inl v)) = 1 / ((k+1 : ℕ) : ℝ)) ∧
      (∀ t j, rank (Y (.inr (t,j))) = rank (F (b j).1 (b j).2) / ((k+1 : ℕ) : ℝ)) := by
  obtain ⟨d,hd,Y,hr,hb,ht,hl⟩ := S.lift b hn F h
  refine ⟨d,hd,Y,?_,hr,hb⟩
  simp [Expansion.Projection.residual, ht, hl,Capacity.Edge.sqNorm,Capacity.Edge.tau]

/-- A zero-loss strategy gives the attained equal-rank witness on the
graph without readouts. -/
theorem lift_old (S : Test Q A k) (hn : 0 < n)
    (F : ∀ x, A x → Assignment (Fin n)) (h : PVM F) (hz : S.loss F = 0) :
    GapCore.Perfect S.oldEdges := by
  let b : Empty → (x : Q) × A x := Empty.elim
  obtain ⟨d, hd, Y, hr, _, _, hl⟩ := S.lift b hn F h
  refine ⟨d, hd, fun v => Y (.inl v), ?_, ?_⟩
  · intro v
    simpa only [Slot, Fintype.card_fin] using hr v
  · rintro ⟨v,w⟩ he
    have hm := S.old_mem_edges b ((S.mem_oldEdges v w).mp he)
    have hsum : ∑ e ∈ S.edges b, overlap (Y e.1) (Y e.2) = 0 := hl.trans hz
    let val (e : Vertex Q Empty k × Vertex Q Empty k) := overlap (Y e.1) (Y e.2)
    have hle : val (.inl v, .inl w) ≤ ∑ e ∈ S.edges b, val e :=
      Finset.single_le_sum (f := val) (fun _ _ => overlap_nonneg _ _) hm
    exact le_antisymm (hle.trans_eq hsum) (overlap_nonneg _ _)

end Networks.Packing.Test
