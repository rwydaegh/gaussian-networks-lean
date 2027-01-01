import Networks.GapHardness

/-! The two error scales in the abstract. Oracle tolerances are in bits. -/
namespace Networks.GapSelected
open GapScale GapAugEncode

theorem scale_exp (n : ℕ) : scale n (2 ^ n) = n := by
  apply min_eq_left
  by_cases hn : n = 0
  · simp [hn]
  have h : 2^n ≤ n * (2^n)^2 := by
    have hu : 2^n ≤ (2 : ℕ)^n * 2^n :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [sq]
    exact hu.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn))
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show 2^n < 1 + n * (2^n)^2 by omega)).le

theorem scale_one (n : ℕ) : scale n 1 = Nat.clog 2 (1+n) := by
  simp only [scale,one_pow,mul_one]
  exact min_eq_right (Nat.clog_le_of_le_pow (by
    have h : n < 2 ^ n := Nat.lt_two_pow_self
    omega))

theorem log_lower (n : ℕ) (hn : 0 < n) :
    Real.logb 2 n ≤ (scale n 1 : ℝ) :=
  (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity : 0 < (n:ℝ))
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))).trans (logb_le_scale (by decide))

theorem log_upper (n : ℕ) (hn : 2 ≤ n) :
    (scale n 1 : ℝ) ≤ 3 * Real.logb 2 n := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : (1:ℝ) < 2 := by norm_num
  have hl : 1 ≤ Real.logb 2 n := by
    simpa using Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ) < 2) hn'
  have hu : Real.logb 2 (1+(n:ℝ)) ≤ 1 + Real.logb 2 n := by
    have h := Real.logb_le_logb_of_le h2 (by positivity : 0 < 1+(n:ℝ))
      (show 1+(n:ℝ) ≤ 2*(n:ℝ) by linarith)
    rw [Real.logb_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)] at h
    simpa using h
  have hp : 0 ≤ Real.logb 2 (1+(n:ℝ)) :=
    Real.logb_nonneg h2 (by simp)
  have hc : scale n 1 = ⌈Real.logb 2 (1+(n:ℝ))⌉₊ := by
    rw [scale_one]
    simpa using (Real.natCeil_logb_natCast 2 (1+n)).symm
  rw [hc]
  linarith only [Nat.ceil_lt_add_one hp, hu, hl]

def exponential (lower : ℕ) : Ceiling where
  G := fun n => 2 ^ n
  effective := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
    (Computable.const 2) Computable.id
  positive n := Nat.succ_le_of_lt (by positivity)
  lower := lower

theorem Obstruction.linear {b : ℚ} (h : Obstruction b) (lower : ℕ) :
    ¬ GapOracle.HasApproximation (fun d => lower ≤ nodeCount d) capacityNats cutSetNats
      (fun d => (b:ℝ) * (nodeCount d:ℝ)) := by
  rintro ⟨p,hp⟩
  apply h (exponential lower)
  refine ⟨p,fun d hd q hq => ?_⟩
  simpa only [exponential,scale_exp] using hp d hd.1 q hq

end Networks.GapSelected

#print axioms Networks.GapSelected.Obstruction.linear

