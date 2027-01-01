import Networks.PackingBase
import Networks.GapCore

/-! With no readouts, deleting the empty summand in the vertex type
identifies the packing residual with the defect in the gap argument. -/

noncomputable section
namespace Networks.Packing.Test

open Expansion.Projection

variable {Q : Type} {A : Q → Type} {k n : ℕ}

def noReadouts (_S : Test Q A k) : Empty → (x : Q) × A x := Empty.elim

def bare (X : Old Q k → Assignment (Fin n)) : Vertex Q Empty k → Assignment (Fin n) :=
  Sum.elim X (fun w => w.2.elim)

theorem loss_bare (S : Test Q A k) [Fintype Q] (X : Old Q k → Assignment (Fin n)) :
    Expansion.loss (S.edges S.noReadouts) overlap (bare X) =
      Expansion.loss S.oldEdges overlap X := by
  symm
  unfold Expansion.loss
  refine Finset.sum_bij (fun e _ => (.inl e.1, .inl e.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    exact S.old_mem_edges S.noReadouts ((S.mem_oldEdges i j).mp hij)
  · intro e _ f _ h
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))
  · rintro ⟨v,w⟩ h
    rcases (S.mem_edges S.noReadouts v w).mp h with
      ⟨i,j,hij,rfl,rfl⟩ | ⟨_,j,_⟩ | ⟨_,j,_⟩
    · exact ⟨(i,j), (S.mem_oldEdges i j).mpr hij, rfl⟩
    · exact j.elim
    · exact j.elim
  · intro e _
    rfl

theorem residual_bare (S : Test Q A k) [Fintype Q] (X : Old Q k → Assignment (Fin n)) :
    residual id (S.edges S.noReadouts) (bare X) = GapCore.defect S.oldEdges X := by
  unfold Expansion.Projection.residual GapCore.defect
  rw [S.loss_bare]
  rfl

end Networks.Packing.Test
