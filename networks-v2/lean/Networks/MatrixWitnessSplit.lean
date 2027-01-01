import Networks.MatrixWitnessFractions

/-! Level-preserving partial isometries for the digit rank equations. -/

noncomputable section

namespace Networks.MatrixWitness

open Networks.MatrixLowerClock Matrix
open scoped Matrix

section Fibers

variable {α J : Type*} [Fintype α] [DecidableEq J]
variable (label : α → J) (p q : α → Prop) [DecidablePred p] [DecidablePred q]

private def fiberSupportEquiv (n : J) :
    {x : {i // p i} // label x.val = n} ≃ {i // label i = n ∧ p i} where
  toFun x := ⟨x.val.val, x.property, x.val.property⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable
  (hcount : ∀ n : J, Fintype.card {i // label i = n ∧ q i} = Fintype.card {i // label i = n ∧ p i})

/-- Choose a matching independently within every label. -/
def fiberMatching : {i // q i} ≃ {i // p i} :=
  (Equiv.sigmaFiberEquiv (fun j : {i // q i} => label j.val)).symm.trans
    ((Equiv.sigmaCongrRight fun n =>
      (fiberSupportEquiv label q n).trans ((equivOfCardEq (hcount n)).trans
        (fiberSupportEquiv label p n).symm)).trans
      (Equiv.sigmaFiberEquiv (fun j : {i // p i} => label j.val)))

theorem fiberMatching_label (j : {i // q i}) :
    label (fiberMatching label p q hcount j).val = label j.val :=
  (((fiberSupportEquiv label p (label j.val)).symm
    (equivOfCardEq (hcount (label j.val)) ⟨j.val, rfl, j.property⟩)).property)

end Fibers

variable {N d k : ℕ} {x : Fin d → ℕ → Bool} {a : ℕ → ℕ}
variable {size : Fin (N + 1) → ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def doubleLevel : Space size Ω ⊕ Space size Ω → Fin (N + 1) :=
  Sum.elim (fun v => v.1.1) (fun v => v.1.1)

omit [DecidableEq Ω] in
theorem doubleLevel_count (n : Fin (N + 1)) (p q : Space size Ω → Prop)
    [DecidablePred p] [DecidablePred q] :
    Fintype.card {i // doubleLevel i = n ∧ twoSupports p q i} =
      Fintype.card {v // atLevel n v ∧ p v} + Fintype.card {v // atLevel n v ∧ q v} := by
  have he (v : Space size Ω ⊕ Space size Ω) :
      doubleLevel v = n ∧ twoSupports p q v ↔
        twoSupports (fun v => atLevel n v ∧ p v) (fun v => atLevel n v ∧ q v) v := by
    cases v <;> rfl
  rw [Fintype.card_congr (Equiv.subtypeEquivRight he), twoSupports_card]

variable (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
variable (r : ClockRankPlan d k x a N)
variable (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
variable (j : Fin d) (t : Fin k)

include hm in
private theorem splitCounts (n : Fin (N + 1)) :
    Fintype.card {v // doubleLevel v = n ∧
        twoSupports (digitSupport (size := size) (Ω := Ω) x j t) (fractionSupport hs r j t.succ) v} =
    Fintype.card {v // doubleLevel v = n ∧
        twoSupports (fractionSupport (Ω := Ω) hs r j t.castSucc) (fractionSupport hs r j t.castSucc) v} := by
  rw [doubleLevel_count, doubleLevel_count, digitSupport_card r hm,
    fractionSupport_card hs r hm, fractionSupport_card hs r hm, ← two_mul]
  exact (r.bit_step n.val (by omega) j t.val t.isLt).symm

/-- The two-copy bit averaging map, chosen within the level blocks. -/
def splitIso : Matrix (Space size Ω ⊕ Space size Ω) (Space size Ω ⊕ Space size Ω) ℝ :=
  partialIso (fiberMatching doubleLevel _ _ (splitCounts hs r hm j t))

theorem splitIso_source :
    (splitIso hs r hm j t)ᵀ * splitIso hs r hm j t =
      fromBlocks (mask (fractionSupport hs r j t.castSucc)) 0 0
        (mask (fractionSupport (Ω := Ω) hs r j t.castSucc)) := by
  rw [splitIso, partial_source_gram, twoSupports_mask]

theorem splitIso_range :
    splitIso hs r hm j t * (splitIso hs r hm j t)ᵀ =
      fromBlocks (mask (digitSupport x j t)) 0 0 (mask (fractionSupport (Ω := Ω) hs r j t.succ)) := by
  rw [splitIso, partial_range_gram, twoSupports_mask]

theorem splitIso_entry_level {u v : Space size Ω ⊕ Space size Ω}
    (hne : doubleLevel u ≠ doubleLevel v) : splitIso hs r hm j t u v = 0 := by
  unfold splitIso
  rw [partial_apply]
  split
  · rename_i hq
    have hh := fiberMatching_label doubleLevel _ _ (splitCounts hs r hm j t) ⟨u, hq⟩
    have he : (fiberMatching doubleLevel _ _ (splitCounts hs r hm j t) ⟨u, hq⟩).val ≠ v :=
      fun he => hne (hh.symm.trans (congrArg doubleLevel he))
    exact ite_eq_right he
  · rfl

end Networks.MatrixWitness
