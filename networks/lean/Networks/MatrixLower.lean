import Networks.Register

/-! Finite rank witnesses for the exact dyadic levels and backward payment. -/

namespace Networks.MatrixLower

open Filter
open scoped BigOperators Topology Classical

/-- Ranks for levels `0` through `L`. The divisors specify the dimensions of
strategy blocks that will be repeated on the levels. `unused` is the rank of
the complement of the levels. -/
structure RankPlan (q : Register.Schedule) (S : ℕ) (P : ℕ → Prop) (d : ℕ → ℕ) (L : ℕ) where
  N : ℕ
  level : ℕ → ℕ
  payment : ℕ → ℕ
  claim : ℕ → ℕ
  unused : ℕ
  N_pos : 0 < N
  level_exact : ∀ l ≤ L, 2 ^ (l + 2) * level l = N
  level_divisible : ∀ l ≤ L, d l ∣ level l
  total : unused + ∑ l ∈ Finset.range (L + 1), level l = N
  payment_last : payment L = 0
  payment_step : ∀ l < L, S * payment l = payment (l + 1) + claim (l + 1)
  payment_fit : ∀ l < L, payment l ≤ level (l + 1)
  claim_exact : ∀ l ≤ L, (claim l : ℝ) / N = q.reward P l

private theorem dyadic_sum_le (L : ℕ) :
    ∑ l ∈ Finset.range (L + 1), (2 : ℕ) ^ (L - l) ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [Finset.sum_range_succ', pow_succ]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    omega

private noncomputable def slotAt (q : Register.Schedule) : ℕ → ℕ :=
  Function.extend q.level q.slots 1

private theorem slotAt_pos (q : Register.Schedule) (l : ℕ) : 0 < slotAt q l := by
  by_cases hl : l ∈ Set.range q.level
  · obtain ⟨j, rfl⟩ := hl
    unfold slotAt
    rw [q.level_strict.injective.extend_apply]
    exact q.slots_pos j
  · unfold slotAt
    rw [Function.extend_apply' _ _ l hl]
    exact Nat.one_pos

/-- Clear the denominators at every depth in a single finite amplification. -/
theorem rankPlan_exists (q : Register.Schedule) {S : ℕ} (hS : 4 ≤ S)
    (P : ℕ → Prop) (d : ℕ → ℕ) (L : ℕ) (hd : ∀ l ≤ L, 0 < d l) :
    Nonempty (RankPlan q S P d L) := by
  let A := ∏ l ∈ Finset.range (L + 1), d l * slotAt q l
  have hA : 0 < A := Finset.prod_pos fun l hl =>
    Nat.mul_pos (hd l (by simpa using hl)) (slotAt_pos q l)
  have hdiv (l : ℕ) (hl : l ≤ L) : d l * slotAt q l ∣ A :=
    Finset.dvd_prod_of_mem _ (by simp; omega : l ∈ Finset.range (L + 1))
  let N := 2 ^ (L + 2) * (S ^ L * A)
  have hS0 : 0 < S := by omega
  have hN : 0 < N := by dsimp [N]; positivity
  let m (l : ℕ) := 2 ^ (L - l) * (S ^ L * A)
  let unit : ℕ → ℕ := Function.extend q.level (fun j => if P j then A / q.slots j else 0) 0
  let c (l : ℕ) := 2 ^ (L - l) * (S ^ L * unit l)
  let term (tick depth : ℕ) := 2 ^ (L - tick) * (S ^ (L - depth) * unit tick)
  let g (l : ℕ) := ∑ k ∈ Finset.range (L - l), term (l + (k + 1)) (k + 1)
  have he (l : ℕ) (hl : l ≤ L) : 2 ^ (l + 2) * m l = N := by
    dsimp [m, N]
    rw [← mul_assoc, ← pow_add, show l + 2 + (L - l) = L + 2 by omega]
  have hmd (l : ℕ) (hl : l ≤ L) : d l ∣ m l := by
    have h : d l ∣ A := (dvd_mul_right (d l) (slotAt q l)).trans (hdiv l hl)
    obtain ⟨n, hn⟩ := h
    dsimp [m]
    rw [hn]
    exact ⟨2 ^ (L - l) * (S ^ L * n), by ac_rfl⟩
  have hmSum : ∑ l ∈ Finset.range (L + 1), m l ≤ N := by
    dsimp [m, N]
    rw [← Finset.sum_mul]
    apply Nat.mul_le_mul_right
    refine (dyadic_sum_le L).trans ?_
    rw [show (2 : ℕ) ^ (L + 2) = 2 ^ (L + 1) * 2 by rw [pow_succ]]
    omega
  have hmStep (l : ℕ) (hl : l < L) : m l = 2 * m (l + 1) := by
    dsimp [m]
    rw [show L - l = (L - (l + 1)) + 1 by omega, pow_succ]
    ac_rfl
  have hu (l : ℕ) : unit l ≤ A := by
    by_cases hl : l ∈ Set.range q.level
    · obtain ⟨j, rfl⟩ := hl
      dsimp [unit]
      rw [q.level_strict.injective.extend_apply]
      split
      · exact Nat.div_le_self _ _
      · exact Nat.zero_le _
    · dsimp [unit]
      rw [Function.extend_apply' _ _ l hl]
      exact Nat.zero_le _
  have hcLe (l : ℕ) : c l ≤ m l := by
    dsimp [c, m]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hu l))
  have hcExact (l : ℕ) (hl : l ≤ L) : (c l : ℝ) / N = q.reward P l := by
    by_cases h : l ∈ Set.range q.level
    · obtain ⟨j, rfl⟩ := h
      have hdj : q.slots j ∣ A := by
        have hs := hdiv (q.level j) hl
        unfold slotAt at hs
        rw [q.level_strict.injective.extend_apply] at hs
        exact (dvd_mul_left (q.slots j) (d (q.level j))).trans hs
      rw [q.reward_at]
      by_cases hj : P j
      · have hc : c (q.level j) * q.slots j = m (q.level j) := by
          dsimp [c, unit]
          rw [q.level_strict.injective.extend_apply, ite_eq_left hj, mul_assoc, mul_assoc,
            Nat.div_mul_cancel hdj]
        have hem : (m (q.level j) : ℝ) / N = (Register.Schedule.levelTrace (q.level j) : ℝ) := by
          have hem' : (2 : ℝ) ^ (q.level j + 2) * m (q.level j) = N := by
            exact_mod_cast he (q.level j) hl
          push_cast [Register.Schedule.levelTrace]
          rw [div_eq_div_iff (by exact_mod_cast hN.ne') (by positivity)]
          nlinarith only [hem']
        have hcz : (c (q.level j) : ℝ) * q.slots j = m (q.level j) := by exact_mod_cast hc
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        have hslots : (q.slots j : ℝ) ≠ 0 := by exact_mod_cast (q.slots_pos j).ne'
        rw [ite_eq_left hj, ← hem, div_div, div_eq_div_iff hN0 (mul_ne_zero hN0 hslots)]
        calc
          _ = ((c (q.level j) : ℝ) * q.slots j) * N := by ring
          _ = _ := by rw [hcz]
      · have hu0 : unit (q.level j) = 0 := by
          dsimp [unit]
          rw [q.level_strict.injective.extend_apply, ite_eq_right hj]
        simp [c, hu0, hj]
    · have hu0 : unit l = 0 := Function.extend_apply' _ _ l h
      simp [q.reward_off P h, c, hu0]
  have hgLast : g L = 0 := by simp [g]
  have hgStep (l : ℕ) (hl : l < L) : S * g l = g (l + 1) + c (l + 1) := by
    have ht (k : ℕ) (hk : k ∈ Finset.range (L - (l + 1))) :
        S * term (l + ((k + 1) + 1)) ((k + 1) + 1) =
          term (l + 1 + (k + 1)) (k + 1) := by
      have hk' := Finset.mem_range.mp hk
      dsimp [term]
      rw [show l + ((k + 1) + 1) = l + 1 + (k + 1) by omega,
        show L - (k + 1) = (L - (k + 1 + 1)) + 1 by omega, pow_succ]
      ac_rfl
    have hfirst : S * term (l + 1) 1 = c (l + 1) := by
      dsimp [term, c]
      have hp : S ^ L = S ^ (L - 1) * S := by
        rw [← pow_succ, show L - 1 + 1 = L by omega]
      rw [hp]
      ac_rfl
    unfold g
    rw [show L - l = (L - (l + 1)) + 1 by omega, Finset.sum_range_succ',
      Nat.mul_add, Finset.mul_sum, Nat.zero_add, hfirst]
    exact congrArg (· + c (l + 1)) (Finset.sum_congr rfl ht)
  have hfitAux (n : ℕ) : ∀ l, L - l = n → l ≤ L →
      g l ≤ m l ∧ (l < L → g l ≤ m (l + 1)) := by
    induction n with
    | zero =>
      intro l hn hl
      obtain rfl : l = L := by omega
      simp [hgLast]
    | succ n ih =>
      intro l hn hl
      have hl' : l < L := by omega
      have hnext := (ih (l + 1) (by omega) (by omega)).1
      have hbound : 2 * g l ≤ S * g l := Nat.mul_le_mul_right _ (by omega)
      rw [hgStep l hl'] at hbound
      have hc := hcLe (l + 1)
      have hf : g l ≤ m (l + 1) := by omega
      exact ⟨by rw [hmStep l hl']; omega, fun _ => hf⟩
  refine ⟨{
    N := N
    level := m
    payment := g
    claim := c
    unused := N - (∑ l ∈ Finset.range (L + 1), m l)
    N_pos := hN
    level_exact := he
    level_divisible := hmd
    total := ?_
    payment_last := hgLast
    payment_step := hgStep
    payment_fit := ?_
    claim_exact := hcExact }⟩
  · exact Nat.sub_add_cancel hmSum
  · exact fun l hl => (hfitAux (L - l) l rfl hl.le).2 hl

namespace RankPlan

variable {q : Register.Schedule} {S : ℕ} {P : ℕ → Prop} {d : ℕ → ℕ} {L : ℕ}

/-- The undiscounted integer payment at the root, normalized by the ambient
rank, equals the discounted finite prefix of the rewards. -/
theorem reward_exact (r : RankPlan q S P d L) (hS : 0 < S) :
    (r.payment 0 : ℝ) / r.N =
      ∑ l ∈ Finset.range L, (S : ℝ)⁻¹ ^ (l + 1) * q.reward P (l + 1) := by
  let g (l : ℕ) := (r.payment l : ℝ) / r.N
  let s : ℝ := S
  have hs : s ≠ 0 := by
    dsimp [s]
    exact_mod_cast hS.ne'
  have hstep (l : ℕ) (hl : l < L) : s * g l = g (l + 1) + q.reward P (l + 1) := by
    have h : s * (r.payment l : ℝ) = r.payment (l + 1) + (r.claim (l + 1) : ℝ) := by
      dsimp [s]
      exact_mod_cast r.payment_step l hl
    dsimp [g]
    rw [← r.claim_exact (l + 1) (by omega), ← mul_div_assoc, h, add_div]
  have hfinite (n : ℕ) (hn : n ≤ L) : g 0 = s⁻¹ ^ n * g n +
      ∑ l ∈ Finset.range n, s⁻¹ ^ (l + 1) * q.reward P (l + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrArg (fun x : ℝ => s⁻¹ ^ (n + 1) * x) (hstep n (by omega))
      change s⁻¹ ^ (n + 1) * (s * g n) =
        s⁻¹ ^ (n + 1) * (g (n + 1) + q.reward P (n + 1)) at h
      have hh : s⁻¹ ^ (n + 1) * (s * g n) = s⁻¹ ^ n * g n := by
        rw [pow_succ, mul_assoc, ← mul_assoc s⁻¹, inv_mul_cancel₀ hs, one_mul]
      rw [hh, mul_add] at h
      rw [ih (by omega), Finset.sum_range_succ]
      linarith
  simpa [g, s, r.payment_last] using hfinite L le_rfl

/-- The root rewards of any sequence of exact finite rank witnesses converge
to the same digit sum as the truncation depth goes to infinity. -/
theorem tendsto_reward (r : ∀ L, RankPlan q S P d L) (hS : 4 ≤ S) :
    Tendsto (fun L => ((r L).payment 0 : ℝ) / (r L).N) atTop (𝓝 (digitSum (q.weight S) P)) := by
  simpa only [reward_exact _ (by omega : 0 < S)] using
    (q.hasSum_discounted_reward P hS).tendsto_sum_nat

end RankPlan
end Networks.MatrixLower

#print axioms Networks.MatrixLower.rankPlan_exists
#print axioms Networks.MatrixLower.RankPlan.reward_exact
#print axioms Networks.MatrixLower.RankPlan.tendsto_reward
