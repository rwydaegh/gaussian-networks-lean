import Networks.MatrixWitnessLevels

/-! Exact ranks for the bit averages on each finite level. -/

noncomputable section

namespace Networks.MatrixWitness

open Networks.MatrixLowerClock Matrix
open scoped Matrix

variable {N d k : ℕ} {x : Fin d → ℕ → Bool} {a : ℕ → ℕ}
variable {size : Fin (N + 1) → ℕ}
variable {Ω : Type*} [Fintype Ω]

/-- Every workspace size is scaled by the same number of ring coordinates. -/
theorem size_step (r : ClockRankPlan d k x a N) (hΩ : 0 < Fintype.card Ω)
    (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val) (n : Fin N) :
    size n.castSucc = 2 * size n.succ := by
  apply Nat.eq_of_mul_eq_mul_right hΩ
  rw [hm, Nat.mul_assoc, hm]
  exact r.level_step n.val n.isLt

theorem exists_size (r : ClockRankPlan d k x a N)
    (hdiv : ∀ n ≤ N, Fintype.card Ω ∣ a n) :
    ∃ size : Fin (N + 1) → ℕ, ∀ n, size n * Fintype.card Ω = r.level n.val := by
  refine ⟨fun n => r.level n.val / Fintype.card Ω, ?_⟩
  intro n
  exact Nat.div_mul_cancel ((hdiv n.val (by omega)).trans (r.level_divisible n.val (by omega)))

variable [DecidableEq Ω]

/-- The selected coordinates for the truncated fraction before carrying. -/
def fractionBase (r : ClockRankPlan d k x a N) (j : Fin d) (t : ℕ) (v : Space size Ω) : Prop :=
  prefixSupport (atLevel v.1.1) (r.rank v.1.1.val j t) v

instance fractionBaseDecidable (r : ClockRankPlan d k x a N) (j : Fin d) (t : ℕ) :
    DecidablePred (fractionBase (size := size) (Ω := Ω) r j t) :=
  Classical.decPred _

theorem fractionBase_card (r : ClockRankPlan d k x a N)
    (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
    (n : Fin (N + 1)) (j : Fin d) (t : ℕ) (ht : t ≤ k) :
    Fintype.card {v : Space size Ω // atLevel n v ∧ fractionBase r j t v} = r.rank n.val j t := by
  have he (v : Space size Ω) :
      atLevel n v ∧ fractionBase r j t v ↔ prefixSupport (atLevel n) (r.rank n.val j t) v := by
    constructor
    · rintro ⟨hl, hv⟩
      change v.1.1 = n at hl
      unfold fractionBase at hv
      simpa only [hl] using hv
    · intro hv
      have hl := prefixSupport_le (atLevel n) _ v hv
      refine ⟨hl, ?_⟩
      change v.1.1 = n at hl
      unfold fractionBase
      simpa only [hl] using hv
  rw [Fintype.card_congr (Equiv.subtypeEquivRight he)]
  exact prefixSupport_card _ _ (by rw [level_card, hm]; exact r.rank_fit n.val (by omega) j t ht)

variable (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)

/-- Use the transported next fraction in the last position. -/
def fractionSupport (r : ClockRankPlan d k x a N) (j : Fin d) (t : Fin (k + 1))
    (v : Space size Ω) : Prop :=
  if t = Fin.last k then carrySupport hs (fractionBase r j 0) v else fractionBase r j t.val v

instance fractionSupportDecidable (r : ClockRankPlan d k x a N) (j : Fin d) (t : Fin (k + 1)) :
    DecidablePred (fractionSupport (Ω := Ω) hs r j t) :=
  Classical.decPred _

theorem fractionSupport_root (r : ClockRankPlan d k x a N) (hk : 0 < k) (j : Fin d) :
    fractionSupport (size := size) (Ω := Ω) hs r j 0 = fractionBase r j 0 := by
  have hh : (0 : Fin (k + 1)) ≠ Fin.last k := fun he => by
    have := congrArg Fin.val he
    simp at this
    omega
  funext v
  simp [fractionSupport, hh]

theorem fractionSupport_card (r : ClockRankPlan d k x a N)
    (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
    (n : Fin (N + 1)) (j : Fin d) (t : Fin (k + 1)) :
    Fintype.card {v : Space size Ω // atLevel n v ∧ fractionSupport hs r j t v} =
      r.rank n.val j t.val := by
  by_cases ht : t = Fin.last k
  · subst t
    cases n using Fin.lastCases with
    | last =>
      have he : IsEmpty {v : Space size Ω // atLevel (Fin.last N) v ∧
          fractionSupport hs r j (Fin.last k) v} := ⟨fun ⟨v, h, hq⟩ => by
          simp only [fractionSupport] at hq
          exact carrySupport_not_last hs _ v hq h⟩
      rw [Fintype.card_eq_zero, Fin.val_last, Fin.val_last, r.terminal]
    | cast n =>
      have he (v : Space size Ω) :
          atLevel n.castSucc v ∧ fractionSupport hs r j (Fin.last k) v ↔
          atLevel n.castSucc v ∧ carrySupport hs (fractionBase r j 0) v := by
        simp [fractionSupport]
      rw [Fintype.card_congr (Equiv.subtypeEquivRight he), carry_level_card,
        fractionBase_card r hm n.succ j 0 (Nat.zero_le _)]
      exact (r.carry n.val n.isLt j).symm
  · have he (v : Space size Ω) :
        atLevel n v ∧ fractionSupport hs r j t v ↔ atLevel n v ∧ fractionBase r j t.val v := by
      simp [fractionSupport, ht]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight he), fractionBase_card r hm n j t.val (by omega)]

/-- The target letter on this level is the scalar bit. -/
def digitSupport (x : Fin d → ℕ → Bool) (j : Fin d) (t : Fin k) (v : Space size Ω) : Prop :=
  x j (k * v.1.1.val + t.val) = true

instance digitSupportDecidable (x : Fin d → ℕ → Bool) (j : Fin d) (t : Fin k) :
    DecidablePred (digitSupport (size := size) (Ω := Ω) x j t) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

theorem digitSupport_card (r : ClockRankPlan d k x a N)
    (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
    (n : Fin (N + 1)) (j : Fin d) (t : Fin k) :
    Fintype.card {v : Space size Ω // atLevel n v ∧ digitSupport x j t v} =
      r.level n.val * bitValue (x j (k * n.val + t.val)) := by
  cases h : x j (k * n.val + t.val)
  · have he : IsEmpty {v : Space size Ω // atLevel n v ∧ digitSupport x j t v} :=
      ⟨fun ⟨v, hv, ht⟩ => by
        change v.1.1 = n at hv
        simp [digitSupport, hv, h] at ht⟩
    simp [Fintype.card_eq_zero, bitValue]
  · have he (v : Space size Ω) : atLevel n v ∧ digitSupport x j t v ↔ atLevel n v := by
      refine ⟨And.left, fun hv => ⟨hv, ?_⟩⟩
      change v.1.1 = n at hv
      simp [digitSupport, hv, h]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight he), level_card, hm]
    simp [bitValue]

end Networks.MatrixWitness
