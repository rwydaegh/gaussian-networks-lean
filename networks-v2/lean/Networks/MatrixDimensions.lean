import Networks.MatrixWitnessFractions
import Networks.MatrixLimit

/-! Choose all finite workspace sizes simultaneously. Local solutions may
require different divisibility factors at every level of every truncation. -/

noncomputable section
namespace Networks.MatrixSample
open MatrixLowerClock MatrixWitness
variable {N d k : ℕ} {a : ℕ → ℕ} {x : Fin d → ℕ → Bool}

theorem ambient_pos (r : ClockRankPlan d k x a N) : 0 < r.ambient := by
  rw [r.ambient_eq]
  have h : 0 < r.level 0 := by
    rw [r.level_eq _ (Nat.zero_le _)]
    exact Nat.mul_pos r.h_pos (by positivity)
  exact lt_of_lt_of_le h (Finset.single_le_sum (f := r.level) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega)))

/-- The factor indexed by Ω is shared by every level, whereas the divisor
and level predicate may depend on the level number. -/
theorem simultaneous (d k N : ℕ) (x : Fin d → ℕ → Bool)
    (Ω : Type) [Fintype Ω] [Nonempty Ω]
    (P : Fin (N + 1) → ℕ → Prop)
    (h : ∀ i, ∃ b : ℕ, 0 < b ∧ ∀ m : ℕ, 0 < m → b ∣ m → P i m) :
    ∃ (a : ℕ → ℕ) (r : ClockRankPlan d k x a N) (size : Fin (N+1) → ℕ),
      (∀ i : Fin N, size i.castSucc = 2 * size i.succ) ∧
      (∀ i, size i * Fintype.card Ω = r.level i.val) ∧ ∀ i, P i (size i) := by
  choose b hb hsol using h
  let a := fun n : ℕ => if hn : n ≤ N then b ⟨n,by omega⟩ * Fintype.card Ω else 1
  have ha (n : ℕ) (hn : n ≤ N) : 0 < a n := by
    rw [show a n = b ⟨n,by omega⟩ * Fintype.card Ω from dite_eq_left hn]
    exact Nat.mul_pos (hb _) Fintype.card_pos
  obtain ⟨r⟩ := clockRankPlan_exists d k x a N ha
  have hdiv (n : ℕ) (hn : n ≤ N) : Fintype.card Ω ∣ a n := by
    rw [show a n = b ⟨n,by omega⟩ * Fintype.card Ω from dite_eq_left hn]
    exact dvd_mul_left _ _
  obtain ⟨size,hm⟩ := exists_size r hdiv
  refine ⟨a,r,size,size_step r Fintype.card_pos hm,hm,fun i => hsol i _ ?_ ?_⟩
  · have hh : 0 < size i * Fintype.card Ω := by
      rw [hm,r.level_eq i.val (by omega)]
      exact Nat.mul_pos r.h_pos (by positivity)
    exact Nat.pos_of_mul_pos_right hh
  · have hi : i.val ≤ N := by omega
    obtain ⟨q,hq⟩ := r.level_divisible i.val hi
    have he : a i.val = b i * Fintype.card Ω := dite_eq_left hi
    refine ⟨q, Nat.eq_of_mul_eq_mul_right (show 0 < Fintype.card Ω from Fintype.card_pos) ?_⟩
    rw [hm,hq,he]
    ac_rfl

end Networks.MatrixSample
#print axioms Networks.MatrixSample.simultaneous
