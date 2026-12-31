import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Computability.Partrec
import Mathlib.Tactic

/-! Integer sizing for the additive gap under a gain ceiling. -/

namespace Networks.GapScale

/-- The gap scale `F(N)` at size `N` with gain ceiling `G`. -/
def scale (N G : ℕ) : ℕ := min N (Nat.clog 2 (1 + N * G ^ 2))

theorem scale_eq_logb (N G : ℕ) :
    scale N G = min N ⌈Real.logb 2 (1 + (N : ℝ) * (G : ℝ) ^ 2)⌉₊ := by
  have h := Real.natCeil_logb_natCast 2 (1 + N * G ^ 2)
  push_cast at h
  simp only [scale, h]

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_clog : Computable (Nat.clog 2) := by
  let p (x k : ℕ) := decide (x ≤ 2 ^ k)
  have hpow : Primrec (fun v : ℕ × ℕ => 2 ^ v.2) :=
    primrec_pow.comp (Primrec.const 2) Primrec.snd
  have hp : Primrec₂ p := (Primrec.nat_le.comp Primrec.fst hpow).decide
  refine (Partrec.rfind hp.to_comp.partrec₂).of_eq_tot ?_
  intro x
  apply Nat.mem_rfind.2
  constructor
  · simp [p, Nat.le_pow_clog (by decide : 1 < 2)]
  · intro j hj
    simp [p, not_le.mpr ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hj)]

theorem computable_scale {G : ℕ → ℕ} (hG : Computable G) :
    Computable (fun N => scale N (G N)) := by
  have hG₂ := primrec_pow.to_comp.comp hG (Computable.const 2)
  have hprod := Primrec.nat_mul.to_comp.comp Computable.id hG₂
  have harg := Primrec.nat_add.to_comp.comp (Computable.const 1) hprod
  exact Primrec.nat_min.to_comp.comp Computable.id (computable_clog.comp harg)

theorem scale_pos {N G : ℕ} (hN : 0 < N) (hG : 1 ≤ G) : 0 < scale N G := by
  have hG₂ : 1 ≤ G ^ 2 := by simpa using Nat.pow_le_pow_left hG 2
  have hprod := Nat.mul_pos hN (by omega : 0 < G ^ 2)
  exact lt_min hN (Nat.clog_pos (by decide) (by omega))

theorem logb_le_scale {N G : ℕ} (hG : 1 ≤ G) :
    Real.logb 2 (1 + (N : ℝ)) ≤ (scale N G : ℝ) := by
  have hG₂ : 1 ≤ G ^ 2 := by simpa using Nat.pow_le_pow_left hG 2
  have hNG : 1 + N ≤ 1 + N * G ^ 2 := by
    simpa using Nat.add_le_add_left (Nat.mul_le_mul_left N hG₂) 1
  have hN : 1 + N ≤ 2 ^ N := by
    have h := (Nat.lt_two_pow_self : N < 2 ^ N)
    omega
  have hscale : Nat.clog 2 (1 + N) ≤ scale N G :=
    le_min (Nat.clog_le_of_le_pow hN) (Nat.clog_mono_right 2 hNG)
  have hceil := Nat.le_ceil (Real.logb 2 ((1 + N : ℕ) : ℝ))
  have hcast := Real.natCeil_logb_natCast 2 (1 + N)
  change ⌈Real.logb 2 ((1 + N : ℕ) : ℝ)⌉₊ = _ at hcast
  rw [hcast] at hceil
  push_cast at hceil
  exact hceil.trans (by exact_mod_cast hscale)

theorem scale_ge_of_pow_le {N G b : ℕ} (hG : 1 ≤ G) (hN : 2 ^ b ≤ N) :
    b ≤ scale N G := by
  have hb : b ≤ N := (show b < 2 ^ b from Nat.lt_two_pow_self).le.trans hN
  have hG₂ : 1 ≤ G ^ 2 := by simpa using Nat.pow_le_pow_left hG 2
  have hNG : N ≤ N * G ^ 2 := by simpa using Nat.mul_le_mul_left N hG₂
  have hlog : b < Nat.clog 2 (1 + N * G ^ 2) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  exact le_min hb hlog.le

/-- An explicit size where the scale bound holds, for any ceiling of at least one. -/
def sizeChoice (k₀ lower : ℕ) : ℕ := max (2 ^ (32 * k₀)) lower

theorem computable_sizeChoice (lower : ℕ) : Computable (fun k₀ => sizeChoice k₀ lower) := by
  have hexp := Primrec.nat_mul.to_comp.comp (Computable.const 32) Computable.id
  have hpow := primrec_pow.to_comp.comp (Computable.const 2) hexp
  exact Primrec.nat_max.to_comp.comp hpow (Computable.const lower)

theorem sizeChoice_spec (G : ℕ → ℕ) (k₀ lower : ℕ)
    (hG : 1 ≤ G (sizeChoice k₀ lower)) :
    lower ≤ sizeChoice k₀ lower ∧ 32 * k₀ ≤ scale (sizeChoice k₀ lower) (G (sizeChoice k₀ lower)) := by
  exact ⟨le_max_right _ _, scale_ge_of_pow_le hG (le_max_left _ _)⟩

/-- Number of disjoint copies of a core with `k₀` users. -/
def copies (N G k₀ : ℕ) : ℕ := scale N G / (16 * k₀)

/-- Total number of users of the replicated core. -/
def users (N G k₀ : ℕ) : ℕ := k₀ * copies N G k₀

theorem computable_copies {G : ℕ → ℕ} (hG : Computable G) (lower : ℕ) :
    Computable (fun k₀ => copies (sizeChoice k₀ lower) (G (sizeChoice k₀ lower)) k₀) := by
  have hscale := (computable_scale hG).comp (computable_sizeChoice lower)
  have hden := Primrec.nat_mul.to_comp.comp (Computable.const 16) Computable.id
  exact Primrec.nat_div.to_comp.comp hscale hden

theorem computable_users {G : ℕ → ℕ} (hG : Computable G) (lower : ℕ) :
    Computable (fun k₀ => users (sizeChoice k₀ lower) (G (sizeChoice k₀ lower)) k₀) :=
  Primrec.nat_mul.to_comp.comp Computable.id (computable_copies hG lower)

theorem copies_pos {N G k₀ : ℕ} (hk₀ : 0 < k₀) (hscale : 32 * k₀ ≤ scale N G) :
    0 < copies N G k₀ := by
  unfold copies
  exact Nat.div_pos (by omega) (by omega)

theorem users_pos {N G k₀ : ℕ} (hk₀ : 0 < k₀) (hscale : 32 * k₀ ≤ scale N G) :
    0 < users N G k₀ := Nat.mul_pos hk₀ (copies_pos hk₀ hscale)

/-- The copy count gives `F/32 ≤ k ≤ F/16`, with no rounding of those bounds. -/
theorem users_bounds {N G k₀ : ℕ} (hk₀ : 0 < k₀) (hscale : 32 * k₀ ≤ scale N G) :
    scale N G ≤ 32 * users N G k₀ ∧ 16 * users N G k₀ ≤ scale N G := by
  have hmod := Nat.mod_add_div (scale N G) (16 * k₀)
  have hrem := Nat.mod_lt (scale N G) (by omega : 0 < 16 * k₀)
  change scale N G % (16 * k₀) + (16 * k₀) * copies N G k₀ = scale N G at hmod
  rw [Nat.mul_assoc, ← users] at hmod
  have hk₀k : k₀ ≤ users N G k₀ :=
    calc
      k₀ = k₀ * 1 := (mul_one k₀).symm
      _ ≤ users N G k₀ := Nat.mul_le_mul_left _ (copies_pos hk₀ hscale)
  omega

/-- Gain of each direct terminal link. -/
def terminalGain (k : ℕ) : ℕ := 2 ^ ((k + 1) / 2)

/-- Relay count in each of the two unit-gain terminal banks. -/
def bankSize (k : ℕ) : ℕ := 2 ^ k + 4

/-- Count before inserting the spare nodes. -/
def nodes (k G : ℕ) : ℕ :=
  if terminalGain k ≤ G then 6 * k + 2 else 2 * bankSize k + 6 * k + 2

theorem terminalGain_sq_ge (k : ℕ) : 2 ^ k ≤ terminalGain k ^ 2 := by
  rw [terminalGain, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem one_le_terminalGain (k : ℕ) : 1 ≤ terminalGain k := by
  unfold terminalGain
  exact Nat.one_le_two_pow

theorem terminalGain_sq_le (k : ℕ) : terminalGain k ^ 2 ≤ 2 ^ (k + 1) := by
  rw [terminalGain, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Largest gain needed at the terminals under the chosen construction. -/
def selectedGain (k G : ℕ) : ℕ := if terminalGain k ≤ G then terminalGain k else 1

theorem selectedGain_bounds {k G : ℕ} (hG : 1 ≤ G) :
    1 ≤ selectedGain k G ∧ selectedGain k G ≤ G := by
  unfold selectedGain
  split
  · exact ⟨one_le_terminalGain k, by assumption⟩
  · exact ⟨le_rfl, hG⟩

/-- The low-gain branch bounds the scale even when the ceiling varies with size. -/
theorem low_gain_scale_le {N G k : ℕ} (hN : 0 < N) (hG : G < terminalGain k) :
    scale N G ≤ Nat.clog 2 N + k + 1 := by
  have hG₂ : G ^ 2 < 2 ^ (k + 1) :=
    (Nat.pow_lt_pow_left hG (by decide : 2 ≠ 0)).trans_le (terminalGain_sq_le k)
  have hprod : N * G ^ 2 < N * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hG₂ hN
  have hceil : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by decide) N
  refine (min_le_right _ _).trans (Nat.clog_le_of_le_pow ?_)
  calc
    1 + N * G ^ 2 ≤ N * 2 ^ (k + 1) := by omega
    _ ≤ 2 ^ Nat.clog 2 N * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hceil
    _ = 2 ^ (Nat.clog 2 N + k + 1) := by rw [← pow_add, Nat.add_assoc]

theorem low_gain_scale_le_logb {N G k : ℕ} (hN : 0 < N) (hG : G < terminalGain k) :
    (scale N G : ℝ) ≤ Real.logb 2 (N : ℝ) + k + 3 := by
  have hceil : (Nat.clog 2 N : ℝ) < Real.logb 2 (N : ℝ) + 1 := by
    rw [← Real.natCeil_logb_natCast]
    exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast (show 1 ≤ N from hN)))
  have hscale : (scale N G : ℝ) ≤ (Nat.clog 2 N : ℝ) + k + 1 := by
    exact_mod_cast low_gain_scale_le hN hG
  linarith

private theorem bank_nodes_le_pow (k : ℕ) :
    2 * bankSize k + 6 * k + 2 ≤ 2 ^ (k + 4) := by
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  rw [bankSize, pow_add]
  norm_num
  omega

/-- Either terminal construction fits with room for at least one padding node. -/
theorem size_lt {N G k₀ : ℕ} (hk₀ : 0 < k₀) (hscale : 32 * k₀ ≤ scale N G) :
    nodes (users N G k₀) G < N := by
  let k := users N G k₀
  have hk : 0 < k := users_pos hk₀ hscale
  have hF : 16 * k ≤ scale N G := (users_bounds hk₀ hscale).2
  have hN : scale N G ≤ N := min_le_left _ _
  change nodes k G < N
  unfold nodes
  split
  · omega
  · rename_i hG
    by_contra! hnodes
    have hceil : Nat.clog 2 N ≤ k + 4 :=
      Nat.clog_le_of_le_pow (hnodes.trans (bank_nodes_le_pow k))
    have hupper := low_gain_scale_le (by omega : 0 < N) (Nat.lt_of_not_ge hG)
    omega

/-- Add exactly the number of relays left over after the terminal choice. -/
theorem padding_count {N G k₀ : ℕ} (hk₀ : 0 < k₀) (hscale : 32 * k₀ ≤ scale N G) :
    0 < N - nodes (users N G k₀) G ∧
      nodes (users N G k₀) G + (N - nodes (users N G k₀) G) = N := by
  have h := size_lt hk₀ hscale
  omega

/-- Forwarding half the observation at each bank relay gives SNR above `2^k`. -/
theorem bank_snr_gt (k : ℕ) :
    (2 : ℝ) ^ k < (bankSize k : ℝ) ^ 2 / ((bankSize k : ℝ) + 4) := by
  have hden : 0 < (bankSize k : ℝ) + 4 := by positivity
  apply (lt_div_iff₀ hden).2
  simp only [bankSize, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  ring_nf
  norm_num

private theorem terminal_log_gt {k : ℕ} {snr : ℝ} (h : (2 : ℝ) ^ k ≤ snr) :
    (k : ℝ) * Real.log 2 / 2 < Real.log (1 + snr) / 2 := by
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  rw [← Real.log_pow]
  exact Real.log_lt_log (by positivity) (by linarith)

theorem direct_rate_gt (k : ℕ) :
    (k : ℝ) * Real.log 2 / 2 < Real.log (1 + (terminalGain k : ℝ) ^ 2) / 2 :=
  terminal_log_gt (by exact_mod_cast terminalGain_sq_ge k)

theorem bank_rate_gt (k : ℕ) :
    (k : ℝ) * Real.log 2 / 2 <
      Real.log (1 + (bankSize k : ℝ) ^ 2 / ((bankSize k : ℝ) + 4)) / 2 :=
  terminal_log_gt (bank_snr_gt k).le

/-- The replicated nats gap is at least `η * F(N) / 32`. -/
theorem gap_nats {N G k₀ : ℕ} {η : ℝ} (hη : 0 ≤ η) (hk₀ : 0 < k₀)
    (hscale : 32 * k₀ ≤ scale N G) :
    η * (scale N G : ℝ) / 32 ≤ η * (users N G k₀ : ℝ) := by
  have husers : (scale N G : ℝ) ≤ 32 * (users N G k₀ : ℝ) := by
    exact_mod_cast (users_bounds hk₀ hscale).1
  have h := mul_le_mul_of_nonneg_left husers hη
  linarith

/-- The replicated bits gap is at least `η * F(N) / (32 * log 2)`. -/
theorem gap_bits {N G k₀ : ℕ} {η : ℝ} (hη : 0 ≤ η) (hk₀ : 0 < k₀)
    (hscale : 32 * k₀ ≤ scale N G) :
    η * (scale N G : ℝ) / (32 * Real.log 2) ≤ η * (users N G k₀ : ℝ) / Real.log 2 := by
  rw [← div_div]
  exact div_le_div_of_nonneg_right (gap_nats hη hk₀ hscale) (by positivity)

/-- An accuracy constant can be fixed uniformly over all gain ceilings and core sizes. -/
theorem exists_accuracy {η : ℝ} (hη : 0 < η) :
    ∃ a : ℚ, 0 < a ∧ ∀ {N G k₀ : ℕ}, 0 < k₀ → 32 * k₀ ≤ scale N G →
      3 * (a : ℝ) * (scale N G : ℝ) < η * (users N G k₀ : ℝ) / Real.log 2 := by
  obtain ⟨a, ha₀, ha⟩ := exists_rat_btwn (show (0 : ℝ) < η / (96 * Real.log 2) by positivity)
  refine ⟨a, by exact_mod_cast ha₀, ?_⟩
  intro N G k₀ hk₀ hscale
  have hF : 0 < (scale N G : ℝ) := by exact_mod_cast (show 0 < scale N G by omega)
  have hmul := (lt_div_iff₀ (by positivity : 0 < 96 * Real.log 2)).mp ha
  have h3 : 3 * (a : ℝ) < η / (32 * Real.log 2) := by
    apply (lt_div_iff₀ (by positivity : 0 < 32 * Real.log 2)).2
    convert hmul using 1
    ring
  refine (mul_lt_mul_of_pos_right h3 hF).trans_le ?_
  rw [div_mul_eq_mul_div]
  exact gap_bits hη.le hk₀ hscale

end Networks.GapScale
