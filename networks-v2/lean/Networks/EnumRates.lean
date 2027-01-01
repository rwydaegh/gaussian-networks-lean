import Networks.FullRelayModel
import Networks.EnumSearchBase

/-!
The loss of one bit per inner block and one extra use per block vanishes
on a reliable sequence with growing block lengths. We choose a rational
error threshold strictly above the error bound of the inner code.
-/

noncomputable section
namespace Networks.Enum

open Capacity

/-- A common threshold for all sufficiently long inner codes. The factor
`k` allows a one-bit loss for each of `k` users. -/
theorem rate_threshold (k : ℕ) {R y : ℝ} (hy : 0 ≤ y) (hyR : y < R) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∃ t : QCode, ε < (t.val : ℝ) ∧
      ∀ {n m : ℕ}, 0 < n → N ≤ n → R - ε ≤ Real.log m / (n : ℝ) →
        y * ((n : ℝ) + 1) < (1 - 2 * (t.val : ℝ)) * Real.log m - (k : ℝ) * Real.log 2 := by
  have hR : 0 < R := hy.trans_lt hyR
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (div_pos (sub_pos.mpr hyR) (by positivity : 0 < 2 * R + 1)))
  obtain ⟨t, rfl⟩ := QCode.surjective_val q
  obtain ⟨ht, ht'⟩ := lt_min_iff.mp hq'
  have hg := (lt_div_iff₀ (by positivity : 0 < 2 * R + 1)).mp ht'
  let a := (t.val : ℝ)
  let d := (1 - 2 * a) * (R - a / 2) - y
  have hd : 0 < d := by
    unfold d a
    nlinarith [sq_nonneg (t.val : ℝ)]
  obtain ⟨N, hN⟩ := exists_nat_gt ((y + (k : ℝ) * Real.log 2) / d)
  refine ⟨a / 2, half_pos hq, N, t, half_lt_self hq, ?_⟩
  intro n m hn hnN hm
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hnN
  have hgap := (div_lt_iff₀ hd).mp (hN.trans_le hNn)
  have he := (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp hm
  have hmul := mul_le_mul_of_nonneg_left he
    (by change 0 ≤ 1 - 2 * (t.val : ℝ); linarith : 0 ≤ 1 - 2 * a)
  change y * ((n : ℝ) + 1) < (1 - 2 * a) * Real.log m - (k : ℝ) * Real.log 2
  unfold d at hgap
  linarith only [hgap, hmul]

variable {ι : Type} [Fintype ι]

/-- Every strict lower bound on an achievable rate is beaten by one finite
code. This argument works for either power convention. -/
theorem dense_inner (H : FullRelayChannel ι) (P : ∀ {n : ℕ}, RelayCode ι n → Prop)
    {R y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ c : RelayCode ι n,
        P c ∧ R - ε ≤ c.rate ∧ H.error c ≤ ε)
    (hy : 0 ≤ y) (hyR : y < R) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : RelayCode ι n, P c ∧ ∃ t : QCode, H.error c < (t.val : ℝ) ∧
      y * ((n : ℝ) + 1) < (1 - 2 * (t.val : ℝ)) * Real.log (Fintype.card c.M) - Real.log 2 := by
  obtain ⟨ε,hε,N,t,ht,hb⟩ := rate_threshold 1 hy hyR
  obtain ⟨n,hn,hnN,c,hc,hr,he⟩ := h ε hε N
  refine ⟨n,hn,c,hc,t,he.trans_lt ht,?_⟩
  simpa only [Nat.cast_one, one_mul] using hb (m := Fintype.card c.M) hn hnN hr

/-- The rates searched in bits per use are cofinal below each achievable
trajectory-power rate. -/
theorem dense_rate (H : FullRelayChannel ι) {R y : ℝ}
    (h : H.achievable R) (hy : 0 ≤ y) (hyR : y < R / Real.log 2) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : RelayCode ι n, c.peak ∧ ∃ t : QCode,
      H.error c < (t.val : ℝ) ∧ y < certRate (Fintype.card c.M) n (t.val : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n,hn,c,hc,t,ht,hb⟩ := dense_inner H (fun c => c.peak) h.2
    (mul_nonneg hy hlog.le) ((lt_div_iff₀ hlog).mp hyR)
  refine ⟨n,hn,c,hc,t,ht,(lt_div_iff₀ hlog).mpr ?_⟩
  exact (lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr hb

/-- The operational conversion uses only the coding theorem for a fixed
inner code. In particular its hypotheses impose no rate of convergence on
the given sequence of expected-power codes. -/
theorem peak_of_average (H : FullRelayChannel ι)
    (outer : ∀ {n : ℕ} (c : RelayCode ι n) {t r : ℝ},
      H.average c → H.error c < t → 0 ≤ r →
      r * ((n : ℝ) + 1) ≤ (1 - 2 * t) * Real.log (Fintype.card c.M) - Real.log 2 →
      H.achievable r)
    {R : ℝ} (h : H.averageAchievable R) : H.achievable R := by
  refine ⟨h.1, ?_⟩
  intro ε hε N
  have hr : H.achievable (max 0 (R - ε / 2)) := by
    rcases le_total (R - ε / 2) 0 with hz | hz
    · rw [max_eq_left hz]
      exact H.zero_achievable
    rw [max_eq_right hz]
    obtain ⟨_,_,c,hc,t,ht,hb⟩ := dense_inner H (fun c => H.average c) h.2 hz
      (sub_lt_self R (half_pos hε))
    exact outer c hc ht hz hb.le
  obtain ⟨n,hn,hnN,c,hc,hr',he⟩ := hr.2 (ε / 2) (half_pos hε) N
  refine ⟨n,hn,hnN,c,hc,?_,he.trans (half_le_self hε.le)⟩
  linarith [le_max_right (0 : ℝ) (R - ε / 2)]

end Networks.Enum
