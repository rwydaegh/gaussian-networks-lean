import Networks.Register

/-! Finite rank witnesses for the binary payment in `clocks.tex`. -/

namespace Networks.MatrixLowerClock

open Filter
open scoped BigOperators Topology

/-- Write a Boolean bit as a natural number. -/
def bitValue (b : Bool) : ℕ := if b then 1 else 0

/-- The integer represented by the next `len` bits starting at `i`. -/
def prefixNumerator (bit : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | len + 1, i => 2 ^ len * bitValue (bit i) + prefixNumerator bit len (i + 1)

private theorem prefixNumerator_le (bit : ℕ → Bool) (len i : ℕ) :
    prefixNumerator bit len i ≤ 2 ^ len := by
  induction len generalizing i with
  | zero => simp [prefixNumerator]
  | succ len ih =>
    have hb : bitValue (bit i) ≤ 1 := by cases bit i <;> decide
    rw [prefixNumerator, pow_succ]
    have hm := Nat.mul_le_mul_left (2 ^ len) hb
    rw [mul_one] at hm
    have := ih (i + 1)
    omega

private theorem dyadic_sum (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (2 : ℕ) ^ (N - n)) + 1 = 2 ^ (N + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ', pow_succ]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    omega

/-- The bit indexed by `k*n+r` is the bit at position `r` of digit `n`.
The auxiliary rank at `r = k` holds the transported next fraction. -/
structure ClockRankPlan (d k : ℕ) (x : Fin d → ℕ → Bool) (a : ℕ → ℕ) (N : ℕ) where
  h : ℕ
  h_pos : 0 < h
  level : ℕ → ℕ
  rank : ℕ → Fin d → ℕ → ℕ
  ambient : ℕ
  root : Fin d → ℕ
  level_eq : ∀ n ≤ N, level n = h * 2 ^ (N - n)
  level_divisible : ∀ n ≤ N, a n ∣ level n
  level_step : ∀ n < N, level n = 2 * level (n + 1)
  ambient_eq : ambient = ∑ n ∈ Finset.range (N + 1), level n
  ambient_closed : ambient + h = 2 * level 0
  rank_fit : ∀ n ≤ N, ∀ j r, r ≤ k → rank n j r ≤ level n
  rank_exact : ∀ n ≤ N, ∀ j r, r ≤ k →
    2 ^ (k * (N + 1) - (k * n + r)) * rank n j r =
      level n * prefixNumerator (x j) (k * (N + 1) - (k * n + r)) (k * n + r)
  bit_step : ∀ n ≤ N, ∀ j r, r < k →
    2 * rank n j r = level n * bitValue (x j (k * n + r)) + rank n j (r + 1)
  carry : ∀ n < N, ∀ j, rank n j k = 2 * rank (n + 1) j 0
  terminal : ∀ j, rank N j k = 0
  root_eq : ∀ j, root j = min (2 * rank 0 j 0) ambient
  root_loss : ∀ j, 2 * rank 0 j 0 - root j ≤ h

/-- One common amplification clears all the binary and strategy denominators. -/
theorem clockRankPlan_exists (d k : ℕ) (x : Fin d → ℕ → Bool) (a : ℕ → ℕ) (N : ℕ)
    (ha : ∀ n ≤ N, 0 < a n) : Nonempty (ClockRankPlan d k x a N) := by
  let M := k * (N + 1)
  let A := ∏ n ∈ Finset.range (N + 1), a n
  have hA : 0 < A := Finset.prod_pos fun n hn => ha n (by simpa using hn)
  let h := 2 ^ M * A
  let m (n : ℕ) := 2 ^ (N - n) * h
  let tail (n : ℕ) (j : Fin d) (r : ℕ) :=
    2 ^ (N - n) * (2 ^ (k * n + r) * A) *
      prefixNumerator (x j) (M - (k * n + r)) (k * n + r)
  let D := ∑ n ∈ Finset.range (N + 1), m n
  have hmStep (n : ℕ) (hn : n < N) : m n = 2 * m (n + 1) := by
    dsimp [m]
    rw [show N - n = (N - (n + 1)) + 1 by omega, pow_succ]
    ac_rfl
  have hD : D + h = 2 * m 0 := by
    calc
      _ = ((∑ n ∈ Finset.range (N + 1), (2 : ℕ) ^ (N - n)) + 1) * h := by
        dsimp [D, m]
        rw [add_mul, Finset.sum_mul, one_mul]
      _ = _ := by
        rw [dyadic_sum, pow_succ]
        simp only [m, Nat.sub_zero]
        ac_rfl
  have hindex (n : ℕ) (hn : n ≤ N) (r : ℕ) (hr : r ≤ k) : k * n + r ≤ M := by
    calc
      _ ≤ k * n + k := Nat.add_le_add_left hr _
      _ = k * (n + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ M := Nat.mul_le_mul_left _ (by omega)
  have hscale (n : ℕ) (i : ℕ) (hi : i ≤ M) :
      2 ^ (N - n) * (2 ^ i * A) * 2 ^ (M - i) = m n := by
    have hp : (2 : ℕ) ^ i * 2 ^ (M - i) = 2 ^ M := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    calc
      _ = 2 ^ (N - n) * ((2 ^ i * 2 ^ (M - i)) * A) := by ac_rfl
      _ = m n := by rw [hp]
  have hfit (n : ℕ) (hn : n ≤ N) (j : Fin d) (r : ℕ) (hr : r ≤ k) :
      tail n j r ≤ m n := by
    dsimp [tail]
    exact (Nat.mul_le_mul_left _ (prefixNumerator_le (x j) _ _)).trans
      (hscale n (k * n + r) (hindex n hn r hr)).le
  have hbit (n : ℕ) (hn : n ≤ N) (j : Fin d) (r : ℕ) (hr : r < k) :
      2 * tail n j r = m n * bitValue (x j (k * n + r)) + tail n j (r + 1) := by
    let i := k * n + r
    have hi : i + 1 ≤ M := by
      have := hindex n hn (r + 1) (by omega)
      simpa only [i, Nat.add_assoc] using this
    have hlen : M - i = (M - (i + 1)) + 1 := by omega
    change 2 * (2 ^ (N - n) * (2 ^ i * A) * prefixNumerator (x j) (M - i) i) =
      m n * bitValue (x j i) + 2 ^ (N - n) * (2 ^ (i + 1) * A) *
        prefixNumerator (x j) (M - (i + 1)) (i + 1)
    rw [hlen, prefixNumerator, ← hscale n (i + 1) hi, pow_succ (2 : ℕ) i]
    ring
  refine ⟨{
    h := h
    h_pos := by dsimp [h]; positivity
    level := m
    rank := tail
    ambient := D
    root := fun j => min (2 * tail 0 j 0) D
    level_eq := fun _ _ => mul_comm _ _
    level_divisible := ?_
    level_step := hmStep
    ambient_eq := rfl
    ambient_closed := hD
    rank_fit := hfit
    rank_exact := ?_
    bit_step := hbit
    carry := ?_
    terminal := ?_
    root_eq := fun _ => rfl
    root_loss := ?_ }⟩
  · intro n hn
    have ha' : a n ∣ A := Finset.dvd_prod_of_mem _ (by simpa using hn)
    obtain ⟨b, hb⟩ := ha'
    refine ⟨2 ^ (N - n) * (2 ^ M * b), ?_⟩
    dsimp [m, h]
    rw [hb]
    ac_rfl
  · intro n hn j r hr
    change 2 ^ (M - (k * n + r)) * tail n j r = m n * _
    dsimp [tail]
    conv_lhs =>
      rw [← mul_assoc, mul_comm (2 ^ (M - (k * n + r))), hscale n _ (hindex n hn r hr)]
  · intro n hn j
    dsimp [tail]
    rw [Nat.add_zero, Nat.mul_add, Nat.mul_one, show N - n = (N - (n + 1)) + 1 by omega,
      pow_succ (2 : ℕ) (N - (n + 1))]
    ac_rfl
  · intro j
    simp [tail, M, Nat.mul_add, prefixNumerator]
  · intro j
    have hf := hfit 0 (Nat.zero_le _) j 0 (Nat.zero_le _)
    omega

/-- The real value of a binary digit stream. -/
noncomputable def streamValue (bit : ℕ → Bool) : ℝ :=
  ∑' l, (1/2 : ℝ) ^ (l + 1) * (bitValue (bit l) : ℝ)

private theorem normalized_prefix (bit : ℕ → Bool) (len i : ℕ) :
    (prefixNumerator bit len i : ℝ) / (2 : ℝ) ^ len =
      ∑ l ∈ Finset.range len, (1/2 : ℝ) ^ (l + 1) * (bitValue (bit (i + l)) : ℝ) := by
  induction len generalizing i with
  | zero => simp [prefixNumerator]
  | succ len ih =>
    rw [prefixNumerator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      add_div, Finset.sum_range_succ']
    have hp : (2 : ℝ) ^ len ≠ 0 := by positivity
    have hb (l : ℕ) : (1/2 : ℝ) ^ (l + 1) * (bitValue (bit (i + 1 + l)) : ℝ) / 2 =
        (1/2 : ℝ) ^ (l + 1 + 1) * (bitValue (bit (i + (l + 1))) : ℝ) := by
      rw [pow_succ]
      rw [show i + 1 + l = i + (l + 1) by omega]
      ring
    calc
      _ = ((bitValue (bit i) : ℝ) / 2) +
          ((prefixNumerator bit len (i + 1) : ℝ) / (2 : ℝ) ^ len) / 2 := by
        rw [pow_succ]
        field_simp
      _ = _ := by
        have hs (f : ℕ → ℝ) : (∑ l ∈ Finset.range len, f l) / 2 =
            ∑ l ∈ Finset.range len, f l / 2 := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
        rw [ih, hs, add_comm]
        simp only [Nat.zero_add, Nat.add_zero, pow_one, one_div_mul_eq_div]
        exact congrArg (· + (bitValue (bit i) : ℝ) / 2) (Finset.sum_congr rfl fun l _ => hb l)

private theorem prefix_tendsto (bit : ℕ → Bool) :
    Tendsto (fun len => (prefixNumerator bit len 0 : ℝ) / (2 : ℝ) ^ len)
      atTop (𝓝 (streamValue bit)) := by
  have hs : Summable (fun l : ℕ => (1/2 : ℝ) ^ l) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs' : Summable (fun l : ℕ => (1/2 : ℝ) ^ (l + 1) * (bitValue (bit l) : ℝ)) := by
    apply Summable.of_nonneg_of_le _ _ (by simpa only [pow_succ] using hs.mul_right (1/2 : ℝ))
    · intro l
      positivity
    · intro l
      have hb : (bitValue (bit l) : ℝ) ≤ 1 := by cases bit l <;> norm_num [bitValue, *]
      simpa only [mul_one, pow_succ] using mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1/2 : ℝ) ^ (l + 1))
  simpa only [normalized_prefix, Nat.zero_add, streamValue] using hs'.hasSum.tendsto_sum_nat

namespace ClockRankPlan

variable {d k : ℕ} {x : Fin d → ℕ → Bool} {a : ℕ → ℕ} {N : ℕ}

/-- The normalized rank at level zero is exactly the finite binary prefix. -/
theorem root_prefix (r : ClockRankPlan d k x a N) (j : Fin d) :
    (r.rank 0 j 0 : ℝ) / r.level 0 =
      (prefixNumerator (x j) (k * (N + 1)) 0 : ℝ) / (2 : ℝ) ^ (k * (N + 1)) := by
  have hm : 0 < r.level 0 := by
    rw [r.level_eq 0 (Nat.zero_le _)]
    have := r.h_pos
    positivity
  rw [div_eq_div_iff (by exact_mod_cast hm.ne') (by positivity), mul_comm]
  have h := r.rank_exact 0 (Nat.zero_le _) j 0 (Nat.zero_le _)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at h
  exact_mod_cast (by simpa only [Nat.mul_comm] using h)

/-- The terminal level and every clipped root lose at most this fraction
of the ambient dimension. -/
theorem terminal_fraction_le (r : ClockRankPlan d k x a N) :
    (r.h : ℝ) / r.ambient ≤ (1/2 : ℝ) ^ N := by
  have hh : (0 : ℝ) < r.h := by exact_mod_cast r.h_pos
  have hm : (r.level 0 : ℝ) = (r.h : ℝ) * (2 : ℝ) ^ N := by
    have hl := r.level_eq 0 (Nat.zero_le _)
    simp only [Nat.sub_zero] at hl
    exact_mod_cast hl
  have hD : (r.ambient : ℝ) + r.h = 2 * r.level 0 := by exact_mod_cast r.ambient_closed
  have hhm : (r.h : ℝ) ≤ r.level 0 := by
    rw [hm]
    exact le_mul_of_one_le_right hh.le (one_le_pow₀ (by norm_num))
  have hmD : (r.level 0 : ℝ) ≤ r.ambient := by linarith
  calc
    _ ≤ (r.h : ℝ) / r.level 0 := div_le_div_of_nonneg_left hh.le (hh.trans_le hhm) hmD
    _ = _ := by rw [hm, div_pow, one_pow, div_mul_eq_div_div, div_self hh.ne']

/-- The fractional loss from clipping the root and normalizing by the
ambient dimension is bounded by the relative size of the terminal level. -/
theorem root_error (r : ClockRankPlan d k x a N) (j : Fin d) :
    |(r.root j : ℝ) / r.ambient - (r.rank 0 j 0 : ℝ) / r.level 0| ≤ (1/2 : ℝ) ^ N := by
  let h : ℝ := r.h
  let m : ℝ := r.level 0
  let D : ℝ := r.ambient
  let f : ℝ := r.rank 0 j 0
  let u : ℝ := r.root j
  change |u / D - f / m| ≤ _
  have hh : 0 < h := by dsimp [h]; exact_mod_cast r.h_pos
  have hm : m = h * 2 ^ N := by
    have hl := r.level_eq 0 (Nat.zero_le _)
    simp only [Nat.sub_zero] at hl
    dsimp [m, h]
    exact_mod_cast hl
  have hm0 : 0 < m := by rw [hm]; positivity
  have hD : D + h = 2 * m := by dsimp [D, h, m]; exact_mod_cast r.ambient_closed
  have hhm : h ≤ m := by
    rw [hm]
    exact le_mul_of_one_le_right hh.le (one_le_pow₀ (by norm_num))
  have hmD : m ≤ D := by linarith
  have hD0 : 0 < D := hm0.trans_le hmD
  have huf : u ≤ 2 * f := by
    have hu := r.root_eq j
    have h := hu.le.trans (min_le_left _ _)
    dsimp [u, f]
    exact_mod_cast h
  have hf : 2 * f - h ≤ u := by
    have hh' : 2 * r.rank 0 j 0 ≤ r.h + r.root j := by
      have := r.root_loss j
      omega
    have hh'' : 2 * f ≤ h + u := by dsimp [f, h, u]; exact_mod_cast hh'
    linarith
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  have hfm : f ≤ m := by
    dsimp [f, m]
    exact_mod_cast r.rank_fit 0 (Nat.zero_le _) j 0 (Nat.zero_le _)
  have hn : |u * m - f * D| ≤ h * m := by
    rw [abs_le]
    have he : u * m - f * D = (u - 2 * f) * m + f * h := by
      rw [show D = 2 * m - h by linarith]
      ring
    rw [he]
    constructor
    · nlinarith [mul_nonneg hf0 hh.le, mul_nonneg (show 0 ≤ u - 2 * f + h by linarith) hm0.le]
    · nlinarith [mul_nonneg (show 0 ≤ 2 * f - u by linarith) hm0.le,
        mul_nonneg (sub_nonneg.mpr hfm) hh.le]
  calc
    _ = |u * m - f * D| / (D * m) := by
      rw [div_sub_div _ _ hD0.ne' hm0.ne', abs_div, abs_of_pos (mul_pos hD0 hm0), mul_comm D f]
    _ ≤ (h * m) / (D * m) := div_le_div_of_nonneg_right hn (mul_nonneg hD0.le hm0.le)
    _ = h / D := mul_div_mul_right _ _ hm0.ne'
    _ ≤ (1/2 : ℝ) ^ N := r.terminal_fraction_le

/-- The clipped roots of the finite rank plans converge to the digit-stream
values as the number of complete base-`2^k` digits tends to infinity. -/
theorem tendsto_root (r : ∀ N, ClockRankPlan d k x a N) (hk : 0 < k) (j : Fin d) :
    Tendsto (fun N => ((r N).root j : ℝ) / (r N).ambient) atTop (𝓝 (streamValue (x j))) := by
  have hlen : Tendsto (fun N : ℕ => k * (N + 1)) atTop atTop := by
    refine tendsto_atTop.2 fun n => eventually_atTop.2 ⟨n, fun l hl => ?_⟩
    exact hl.trans ((Nat.le_succ l).trans (by simpa using Nat.mul_le_mul_right (l + 1) hk))
  have hp := (prefix_tendsto (x j)).comp hlen
  change Tendsto (fun N : ℕ => (prefixNumerator (x j) (k * (N + 1)) 0 : ℝ) /
    (2 : ℝ) ^ (k * (N + 1))) atTop (𝓝 (streamValue (x j))) at hp
  have hp' : Tendsto (fun N => ((r N).rank 0 j 0 : ℝ) / (r N).level 0)
      atTop (𝓝 (streamValue (x j))) := by
    simpa only [root_prefix] using hp
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hneg : Tendsto (fun N : ℕ => -(1/2 : ℝ) ^ N) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using hgeom.neg
  have he' : Tendsto (fun N => ((r N).root j : ℝ) / (r N).ambient -
      ((r N).rank 0 j 0 : ℝ) / (r N).level 0) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hgeom
    · intro N
      exact (abs_le.mp ((r N).root_error j)).1
    · intro N
      exact (abs_le.mp ((r N).root_error j)).2
  simpa only [sub_add_cancel, zero_add] using he'.add hp'

end ClockRankPlan

/-- The finite witnesses can be chosen for all depths at once. The limit
holds in every coordinate for the same family. -/
theorem clockRankPlans_tendsto (d k : ℕ) (x : Fin d → ℕ → Bool) (a : ℕ → ℕ)
    (hk : 0 < k) (ha : ∀ n, 0 < a n) :
    ∃ r : ∀ N, ClockRankPlan d k x a N, ∀ j,
      Tendsto (fun N => ((r N).root j : ℝ) / (r N).ambient) atTop (𝓝 (streamValue (x j))) := by
  let r (N : ℕ) := Classical.choice (clockRankPlan_exists d k x a N (fun n _ => ha n))
  exact ⟨r, fun j => ClockRankPlan.tendsto_root r hk j⟩

end Networks.MatrixLowerClock

#print axioms Networks.MatrixLowerClock.clockRankPlan_exists

#print axioms Networks.MatrixLowerClock.ClockRankPlan.tendsto_root
#print axioms Networks.MatrixLowerClock.clockRankPlans_tendsto
