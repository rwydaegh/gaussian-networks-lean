import Networks.DoveCatalog
import Networks.DoveSigns

/-! Admit a signed question together with comparisons to its named indicators. -/

namespace Networks.Dove.Family

variable {V I : Type} [Fintype V] {n : I → ℕ}
variable (F : Family V I n) (N : ℕ) (r : V)

/-- The catalogue contains a copy of the signed question with comparisons
to all specified signs and every named projection that equals an outcome
throughout the family. -/
theorem indicators {k : ℕ} (hN : Fintype.card (Bits k) ≤ N)
    (x : Fin k → V) (Q : ∀ i, SignedContext (Mat (n i)) k)
    (hx : ∀ i j, F.X i (x j) = signProjection ((Q i).sign j)) :
    ∃ c : F.Question N, ∃ e : Bits k ≃ ↥((F.catalog N r).fibre c),
      (∀ s j, (F.catalog N r).inconsistent (x j) (s j) (e s).val) ∧
      (∀ (v : V) (s : Bits k), (∀ i, F.X i v = (Q i).outcome s) → ∀ t,
        (F.catalog N r).inconsistent v (!(decide (t = s))) (e t).val) := by
  classical
  let bad (v : V) (b : Bool) (t : Bits k) : Prop :=
    (∃ j, v = x j ∧ b = t j) ∨
      (∃ s, (∀ i, F.X i v = (Q i).outcome s) ∧ b = !(decide (t = s)))
  have hadmit (i : I) : ∃ J : Joint (Bits k) (n i), ∀ v b t, bad v b t →
      F.X i v * J.Y t = if b then 0 else J.Y t := by
    refine ⟨{
      Y := (Q i).outcome
      proj := fun s => ⟨(Q i).outcome_star s, (Q i).outcome_sq s⟩
      sum := (Q i).sum_outcome
      orth := fun s t h => by simp [(Q i).outcome_mul, h]
    }, ?_⟩
    intro v b t hb
    change F.X i v * (Q i).outcome t = if b then 0 else (Q i).outcome t
    rcases hb with ⟨j, rfl, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [hx i j, signProjection, Algebra.smul_mul_assoc, add_mul, one_mul,
        (Q i).sign_mul_outcome]
      cases t j
      · change (1 / 2 : ℚ) • ((Q i).outcome t + (Q i).outcome t) = (Q i).outcome t
        rw [← two_smul ℚ ((Q i).outcome t), smul_smul]
        norm_num
      · change (1 / 2 : ℚ) • ((Q i).outcome t + -(Q i).outcome t) = 0
        rw [add_neg_cancel, smul_zero]
    · rw [hs i, (Q i).outcome_mul]
      by_cases h : t = s
      · subst t
        simp
      · simp [h, Ne.symm h]
  obtain ⟨c, e, he⟩ := F.admit_question N r hN bad hadmit
  exact ⟨c, e, fun t j => he _ _ _ (Or.inl ⟨j, rfl, rfl⟩),
    fun v s hv t => he v _ t (Or.inr ⟨s, hv, rfl⟩)⟩

end Networks.Dove.Family
