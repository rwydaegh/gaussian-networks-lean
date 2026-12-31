import LinearTest.Perfect
import LinearTest.BitTable

/-!
# Projective strategies with 16 answer labels
-/

noncomputable section

namespace Capacity.LIN

open LinearTest
open scoped BigOperators

private theorem extend_pvm {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
    (e : α ↪ β) {M : α → Matrix (Fin k) (Fin k) ℂ} (h : Measurement.PVM M) :
    Measurement.PVM (Function.extend e M (fun _ => 0)) := by
  classical
  have inside (a : α) : Function.extend e M (fun _ => 0) (e a) = M a :=
    e.injective.extend_apply M (fun _ => 0) a
  have outside {b : β} (hb : b ∉ Set.range e) :
      Function.extend e M (fun _ => 0) b = 0 :=
    Function.extend_apply' M (fun _ => 0) b hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    by_cases hb : b ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hb
      rw [inside]
      exact h.herm a
    · rw [outside hb, Matrix.conjTranspose_zero]
  · intro b
    by_cases hb : b ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hb
      rw [inside]
      exact h.idem a
    · rw [outside hb, zero_mul]
  · intro b c hbc
    by_cases hb : b ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hb
      by_cases hc : c ∈ Set.range e
      · obtain ⟨a', rfl⟩ := hc
        rw [inside, inside]
        exact h.orth a a' (fun he => hbc (congrArg e he))
      · rw [outside hc, mul_zero]
    · rw [outside hb, zero_mul]
  · calc
      _ = ∑ b ∈ (Finset.univ : Finset α).map e, Function.extend e M (fun _ => 0) b := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro b _ hb
        apply outside
        rintro ⟨a, rfl⟩
        exact hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      _ = ∑ a, M a := by rw [Finset.sum_map]; simp only [inside]
      _ = 1 := h.total

private def aliceLabel {G : Game.LCS} (hg : Game.ArityFour G) (r : Fin G.rows) :
    Game.Answer G r ↪ Fin 16 where
  toFun a := ⟨(Flat.bitsEquiv _ a).val, (Flat.bitsEquiv _ a).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hg r))⟩
  inj' := by
    intro a b h
    exact (Flat.bitsEquiv _).injective (Fin.ext (congrArg (fun c : Fin 16 => c.val) h))

private def bobLabel : Bool ↪ Fin 16 where
  toFun b := ⟨b.toNat, by cases b <;> decide⟩
  inj' := by
    intro b c h
    cases b <;> cases c <;> first | rfl | cases h

private theorem aliceLabel_bit {G : Game.LCS} (hg : Game.ArityFour G) (r : Fin G.rows)
    (a : Game.Answer G r) (i : Fin (G.arity r)) :
    Flat.bits (aliceLabel hg r a).val i.val = a i :=
  Flat.bitsEquiv_apply a i

private theorem bobLabel_bit (b : Bool) : Flat.bits (bobLabel b).val 0 = b := by
  cases b <;> rfl

/-- Attained perfection yields projective measurements on the fixed answer alphabets.
  For every sampled incidence, the product for a rejected answer pair is zero. -/
theorem padded_solution {G : Game.LCS} (hg : Game.ArityFour G) (h : Game.attained G) :
    ∃ (k : ℕ) (_ : 0 < k)
      (P : Fin G.rows → Fin 16 → Matrix (Fin k) (Fin k) ℂ)
      (Q : Fin G.vars → Fin 16 → Matrix (Fin k) (Fin k) ℂ),
      (∀ r a, (P r a).IsHermitian ∧ P r a * P r a = P r a) ∧
      (∀ j b, (Q j b).IsHermitian ∧ Q j b * Q j b = Q j b) ∧
      (∀ r, ∑ a, P r a = 1) ∧ (∀ j, ∑ b, Q j b = 1) ∧
      (∀ r, r ∈ Set.range G.draw → ∀ i (a b : Fin 16),
        Game.accepts (G := G) r i (fun j => Flat.bits a.val j.val) (Flat.bits b.val 0) =
          false → P r a * Q (G.port r i) b = 0) := by
  classical
  obtain ⟨k, hk, ⟨A⟩⟩ := Game.sampled_of_attained h
  let R (r : Fin G.rows) (i : Fin (G.arity r)) := A.R (G.port r i)
  have fam (r : Fin G.rows) (hr : r ∈ Set.range G.draw) : Measurement.RowFamily (R r) :=
    ⟨fun i => A.refl (G.port r i), A.comm r hr⟩
  let J (r : Fin G.rows) : Game.Answer G r → Matrix (Fin k) (Fin k) ℂ :=
    if r ∈ Set.range G.draw then Measurement.joint (R r)
    else Measurement.joint (fun _ => 1)
  have hj (r : Fin G.rows) : Measurement.PVM (J r) := by
    by_cases hr : r ∈ Set.range G.draw
    · simpa only [J, ite_eq_left hr] using Measurement.joint_pvm (fam r hr)
    · simp only [J, ite_eq_right hr]
      exact Measurement.joint_pvm
        ⟨fun _ => ⟨Matrix.conjTranspose_one, one_mul 1⟩, fun _ _ => rfl⟩
  let P (r : Fin G.rows) := Function.extend (aliceLabel hg r) (J r) (fun _ => 0)
  let Q (j : Fin G.vars) := Function.extend bobLabel (Measurement.proj (A.R j)) (fun _ => 0)
  have hP (r : Fin G.rows) : Measurement.PVM (P r) := extend_pvm _ (hj r)
  have hQ (j : Fin G.vars) : Measurement.PVM (Q j) :=
    extend_pvm _ (Measurement.proj_pvm (A.refl j))
  refine ⟨k, hk, P, Q, fun r a => ⟨(hP r).herm a, (hP r).idem a⟩,
    fun j b => ⟨(hQ j).herm b, (hQ j).idem b⟩, fun r => (hP r).total,
    fun j => (hQ j).total, ?_⟩
  intro r hr i a b hab
  by_cases ha : a ∈ Set.range (aliceLabel hg r)
  · obtain ⟨a', rfl⟩ := ha
    by_cases hb : b ∈ Set.range bobLabel
    · obtain ⟨b', rfl⟩ := hb
      simp only [aliceLabel_bit, bobLabel_bit] at hab
      change Function.extend (aliceLabel hg r) (J r) (fun _ => 0) (aliceLabel hg r a') *
        Function.extend bobLabel (Measurement.proj (A.R (G.port r i))) (fun _ => 0)
          (bobLabel b') = 0
      rw [(aliceLabel hg r).injective.extend_apply, bobLabel.injective.extend_apply]
      simp only [J, ite_eq_left hr]
      by_cases hp : Game.parity a' = G.rhs r
      · have hm : a' i ≠ b' := by
          intro hm
          simp [Game.accepts, hp, hm] at hab
        exact (Measurement.response (fam r hr) a' i b').trans (ite_eq_right hm)
      · have hz := Measurement.parity_zero (fam r hr) (A.prod r hr) a'
          (by rwa [← Game.parity_eq])
        rw [hz, zero_mul]
    · change P r (aliceLabel hg r a') *
        Function.extend bobLabel (Measurement.proj (A.R (G.port r i))) (fun _ => 0) b = 0
      rw [Function.extend_apply' _ _ _ hb, mul_zero]
  · change Function.extend (aliceLabel hg r) (J r) (fun _ => 0) a * Q (G.port r i) b = 0
    rw [Function.extend_apply' _ _ _ ha, zero_mul]

end Capacity.LIN
