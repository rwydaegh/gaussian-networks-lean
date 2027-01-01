import Networks.GamePorts

/-! Degree bounds for the occurrence graph of a finite measured game. -/

noncomputable section
namespace Networks.GamePorts

open Capacity GameLoss
open scoped Classical

variable {d : ℕ} {κ : ℝ} (P : PortData 16 d κ)

private def oppositePort (side : Bool) (p : Point P) : Point P :=
  if h : ∃ t, P.game.port (t, side) = p then
    P.game.port (Classical.choose h, !side)
  else p

private theorem oppositePort_eq (side : Bool) (t : Fin P.tests) {p : Point P}
    (ht : P.game.port (t, side) = p) :
    oppositePort P side p = P.game.port (t, !side) := by
  unfold oppositePort
  split
  · rename_i h
    have hpair := P.game.port_injective ((Classical.choose_spec h).trans ht.symm)
    have htest : Classical.choose h = t := congrArg Prod.fst hpair
    rw [htest]
  · rename_i h
    exact (h ⟨t, ht⟩).elim

private def moveBack (g : Fin d) (p : Point P) : Point P :=
  ⟨p.1, (P.step g p.1).symm p.2⟩

private theorem moveBack_move (g : Fin d) (p : Point P) :
    moveBack P g (move P g p) = p := by
  rcases p with ⟨x, i⟩
  simp [moveBack]

private theorem card_le_of_mem_insert_image {α : Type*} [DecidableEq α] {s : Finset α}
    (a : α) (f : Fin d → α) (h : ∀ b ∈ s, b = a ∨ ∃ g, f g = b) :
    s.card ≤ d + 1 := by
  calc
    s.card ≤ (insert a (Finset.univ.image f)).card := by
      apply Finset.card_le_card
      intro b hb
      rcases h b hb with rfl | ⟨g, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ _))
    _ ≤ (Finset.univ.image f).card + 1 := Finset.card_insert_le _ _
    _ ≤ d + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Nat.add_le_add_right (Finset.card_image_le (s := Finset.univ) (f := f)) 1

/-- Every point has at most one test edge and at most one edge per move in each direction. -/
theorem degree (e : Point P ≃ Fin (Fintype.card (Point P))) :
    let H := Finset.univ.filter
      (fun v : Fin _ × Fin _ => RawAdj P (e.symm v.1) (e.symm v.2))
    (∀ x, (H.filter fun v => v.1 = x).card ≤ d + 1) ∧
      (∀ x, (H.filter fun v => v.2 = x).card ≤ d + 1) := by
  dsimp only
  constructor
  · intro x
    apply card_le_of_mem_insert_image (x, e (oppositePort P false (e.symm x)))
      (fun g => (x, e (move P g (e.symm x))))
    rintro ⟨p, q⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨hadj, hpx⟩
    change p = x at hpx
    subst p
    rcases (Finset.mem_filter.mp hadj).2.2 with ⟨t, ht, ht'⟩ | ⟨g, hg⟩
    · left
      refine Prod.ext rfl ?_
      change q = e (oppositePort P false (e.symm x))
      rw [oppositePort_eq P false t ht]
      change q = e (P.game.port (t, true))
      rw [ht', e.apply_symm_apply]
    · right
      refine ⟨g, Prod.ext rfl ?_⟩
      change e (move P g (e.symm x)) = q
      rw [hg, e.apply_symm_apply]
  · intro x
    apply card_le_of_mem_insert_image (e (oppositePort P true (e.symm x)), x)
      (fun g => (e (moveBack P g (e.symm x)), x))
    rintro ⟨p, q⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨hadj, hqx⟩
    change q = x at hqx
    subst q
    rcases (Finset.mem_filter.mp hadj).2.2 with ⟨t, ht, ht'⟩ | ⟨g, hg⟩
    · left
      refine Prod.ext ?_ rfl
      change p = e (oppositePort P true (e.symm x))
      rw [oppositePort_eq P true t ht']
      change p = e (P.game.port (t, false))
      rw [ht, e.apply_symm_apply]
    · right
      refine ⟨g, Prod.ext ?_ rfl⟩
      change e (moveBack P g (e.symm x)) = p
      rw [← hg, moveBack_move, e.apply_symm_apply]

end Networks.GamePorts
