import Networks.PackingRecovery
import Networks.PackingLift
import Networks.PackingDegree

/-! The disjoint-clique packing lemma. For a test with one orientation
per comparison, every graph edge is counted exactly once. -/

noncomputable section
namespace Networks.Packing
open Expansion.Projection

variable {Q R : Type} {A : Q → Type} {k d : ℕ}

theorem old_card (Q : Type) [Fintype Q] (k : ℕ) :
    Fintype.card (Old Q k) = Fintype.card Q * ((k + 1) * (k + 2)) := by
  simp only [Old, Clique, Slot, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  ring

theorem vertex_card (Q R : Type) [Fintype Q] [Fintype R] (k : ℕ) :
    Fintype.card (Vertex Q R k) =
      Fintype.card Q * ((k + 1) * (k + 2)) + (k + 1) * Fintype.card R := by
  rw [Fintype.card_sum, old_card, Fintype.card_prod, Fintype.card_fin]

namespace Test
variable (S : Test Q A k)

def Oriented : Prop := ∀ x y, (x,y) ∈ S.H → (y,x) ∉ S.H

private def level (v : Old Q k) : ℕ :=
  (v.1.2.elim (k+1) (fun _ => 0)) + v.2.val

private theorem level_or_comparison {v w : Old Q k} (h : S.OldRel v w) :
    (v.1.1 = w.1.1 ∧ level v < level w) ∨ (v.1.1,w.1.1) ∈ S.H := by
  rcases h with ⟨j,s,r,hlt,rfl,rfl⟩ | ⟨x,t,s,_,rfl,rfl⟩ |
    ⟨x,t,a,u,_,_,rfl,rfl⟩ | ⟨x,y,t,u,hxy,_,rfl,rfl⟩ | ⟨x,y,t,a,c,hxy,_,rfl,rfl⟩
  · exact Or.inl ⟨rfl, Nat.add_lt_add_left hlt _⟩
  · exact Or.inl ⟨rfl, by simpa [level,copy,anchor] using
      (s.isLt.trans_le (Nat.le_add_right _ t.val))⟩
  · exact Or.inl ⟨rfl, by simpa [level,answer,copy,anchor] using
      ((S.color x a).castSucc.isLt.trans_le (Nat.le_add_right _ u.val))⟩
  · exact Or.inr hxy
  · exact Or.inr hxy

theorem oldRel_asymm (ho : S.Oriented) {v w : Old Q k} (h : S.OldRel v w) :
    ¬ S.OldRel w v := by
  intro hr
  rcases S.level_or_comparison h with ⟨he,hlt⟩ | he <;>
    rcases S.level_or_comparison hr with ⟨hf,hgt⟩ | hf
  · exact hlt.not_ge hgt.le
  · rw [he] at hf
    exact S.loopless _ hf
  · rw [hf] at he
    exact S.loopless _ he
  · exact ho _ _ he hf

theorem edges_asymm [Fintype Q] [Fintype R] (b : R → (x : Q) × A x)
    (ho : S.Oriented) (v w : Vertex Q R k) (h : (v,w) ∈ S.edges b) :
    (w,v) ∉ S.edges b := by
  intro hr
  rcases (S.mem_edges b v w).mp h with
    ⟨i,j,hij,rfl,rfl⟩ | ⟨t,j,u,_,rfl,rfl⟩ | ⟨t,j,s,_,rfl,rfl⟩
  · rcases (S.mem_edges b _ _).mp hr with
      ⟨p,q,hpq,hjp,hiq⟩ | ⟨_,_,_,_,_,he⟩ | ⟨_,_,_,_,_,he⟩
    · obtain rfl := Sum.inl.inj hjp
      obtain rfl := Sum.inl.inj hiq
      exact S.oldRel_asymm ho hij hpq
    · cases he
    · cases he
  all_goals
    rcases (S.mem_edges b _ _).mp hr with
      ⟨_,_,_,he,_⟩ | ⟨_,_,_,_,he,_⟩ | ⟨_,_,_,_,he,_⟩ <;> cases he

end Test

/-- For fixed palette and degree the coefficient is uniform in the test,
the readouts and the dimension. The same graph supplies both directions. -/
theorem packing (k d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q R : Type} [Fintype Q] [Fintype R] {A : Q → Type}
      [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
      (S : Test Q A k) (b : R → (x : Q) × A x), S.Oriented → S.Degree d →
      (∀ v w, (v,w) ∈ S.edges b → (w,v) ∉ S.edges b) ∧
      (∀ j, cliqueEdges id (Slot k × R) j ⊆ S.edges b) ∧
      (∀ {n : ℕ}, 0 < n → ∀ F : ∀ x, A x → Assignment (Fin n), PVM F →
        ∃ m : ℕ, 0 < m ∧ ∃ Y : Vertex Q R k → Assignment (Fin m),
          residual id (S.edges b) Y = S.loss F ∧
          (∀ v, rank (Y (.inl v)) = 1 / ((k+1 : ℕ) : ℝ)) ∧
          (∀ t j, rank (Y (.inr (t,j))) = rank (F (b j).1 (b j).2) / ((k+1 : ℕ) : ℝ))) ∧
      (∀ {n : ℕ}, 0 < n → ∀ Y : Vertex Q R k → Assignment (Fin n),
        ∃ F : ∀ x, A x → Assignment (Fin n), PVM F ∧
          S.loss F ≤ C * residual id (S.edges b) Y ∧
          ∀ j, (∑ t, rank (Y (.inr (t,j)))) ≤ rank (F (b j).1 (b j).2) +
            C * residual id (S.edges b) Y) := by
  obtain ⟨C,hC,hr⟩ := recovery k d
  exact ⟨C,hC,fun S b ho hd => ⟨S.edges_asymm b ho, S.clique_subset b,
    fun hn F hF => S.lift_residual b hn F hF, hr S b hd⟩⟩

end Networks.Packing
