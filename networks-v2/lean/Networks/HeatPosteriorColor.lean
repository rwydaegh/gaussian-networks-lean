import Networks.HeatInterface

/-! A degree-dependent coloring of the finite sender neighborhoods. -/

namespace Networks.HeatPosterior

open scoped Classical
open Finset

/-- One plus the number of colors used in the posterior objective. -/
def posteriorFactor (Δ : ℕ) : ℕ := 2 + (Δ + 1) * (2 * Δ + 1)

variable {V : Type} [Fintype V] [DecidableEq V]

private def neighbors (E : Finset (V × V)) (a : V × Bool) : Finset (V × Bool) :=
  (insert a.1 (Heat.outgoing E a.1)).biUnion fun i => (Heat.senders E i).erase a

private theorem mem_sender_iff {E : Finset (V × V)} {i : V} {a : V × Bool} :
    a ∈ Heat.senders E i ↔ a.1 = i ∨ (a.1, i) ∈ E := by
  simp [Heat.senders, Heat.neighborhood]

private theorem mem_neighbors {E : Finset (V × V)} {i : V} {a b : V × Bool}
    (ha : a ∈ Heat.senders E i) (hb : b ∈ Heat.senders E i) (hne : b ≠ a) :
    b ∈ neighbors E a := by
  refine mem_biUnion.mpr ⟨i, ?_, mem_erase.mpr ⟨hne, hb⟩⟩
  rcases mem_sender_iff.mp ha with h | h
  · exact mem_insert.mpr (Or.inl h.symm)
  · exact mem_insert.mpr (Or.inr (Heat.mem_outgoing.mpr h))

private theorem neighbors_card {Δ : ℕ} {E : Finset (V × V)}
    (hE : Heat.Bounded Δ E) (a : V × Bool) :
    (neighbors E a).card ≤ (Δ + 1) * (2 * Δ + 1) := by
  let I := insert a.1 (Heat.outgoing E a.1)
  have hI : I.card ≤ Δ + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (hE.outdegree _) 1)
  change (I.biUnion fun i => (Heat.senders E i).erase a).card ≤ _
  refine (card_biUnion_le_card_mul I (fun i => (Heat.senders E i).erase a) _ ?_).trans
    (Nat.mul_le_mul_right _ hI)
  intro i hi
  have ha : a ∈ Heat.senders E i := by
    rcases mem_insert.mp hi with h | h
    · exact mem_sender_iff.mpr (Or.inl h.symm)
    · exact mem_sender_iff.mpr (Or.inr (Heat.mem_outgoing.mp h))
  have hs : (Heat.senders E i).card ≤ (Δ + 1) * 2 := by
    simp only [Heat.senders, card_product, card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans
      (Nat.add_le_add_right (hE.indegree _) 1))
  rw [card_erase_of_mem ha]
  omega

/-- Every receiver neighborhood can use distinct colors within a single palette
whose size depends only on the degree bound. -/
theorem exists_sender_coloring {Δ : ℕ} (E : Finset (V × V)) (hE : Heat.Bounded Δ E) :
    ∃ c : (V × Bool) → Fin (1 + (Δ + 1) * (2 * Δ + 1)),
      ∀ j, Set.InjOn c ↑(Heat.senders E j) := by
  let D := (Δ + 1) * (2 * Δ + 1)
  have hcolor (s : Finset (V × Bool)) :
      ∃ c : (V × Bool) → Fin (1 + D), ∀ j, Set.InjOn c ↑(s ∩ Heat.senders E j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s has ih =>
      obtain ⟨c, hc⟩ := ih
      let used := (neighbors E a).image c
      have hused : used.card ≤ D := card_image_le.trans (neighbors_card hE a)
      have hfree : ∃ k : Fin (1 + D), k ∉ used := by
        by_contra! h
        have hEq : used = Finset.univ := eq_univ_of_forall h
        rw [hEq, card_univ, Fintype.card_fin] at hused
        omega
      obtain ⟨k, hk⟩ := hfree
      refine ⟨Function.update c a k, fun j u hu v hv he => ?_⟩
      obtain ⟨hus, huj⟩ := mem_inter.mp (show u ∈ insert a s ∩ Heat.senders E j from hu)
      obtain ⟨hvs, hvj⟩ := mem_inter.mp (show v ∈ insert a s ∩ Heat.senders E j from hv)
      by_cases hua : u = a
      · subst u
        by_cases hva : v = a
        · exact hva.symm
        · rw [Function.update_self, Function.update_of_ne hva] at he
          exact (hk (he ▸ mem_image_of_mem c (mem_neighbors huj hvj hva))).elim
      · by_cases hva : v = a
        · subst v
          rw [Function.update_of_ne hua, Function.update_self] at he
          exact (hk (he ▸ mem_image_of_mem c (mem_neighbors hvj huj hua))).elim
        · rw [Function.update_of_ne hua, Function.update_of_ne hva] at he
          exact hc j (mem_inter.mpr ⟨mem_of_mem_insert_of_ne hus hua, huj⟩)
            (mem_inter.mpr ⟨mem_of_mem_insert_of_ne hvs hva, hvj⟩) he
  simpa only [univ_inter, D] using hcolor Finset.univ

end Networks.HeatPosterior
