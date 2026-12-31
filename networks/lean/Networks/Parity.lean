import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The scalar optimization in the parity relay construction

Rates are in nats. The variables `T` and `δ` are the gate total correlation
and the sum of the coherent-channel deficits, both per use. The three
inequalities concern the delivered rate after removing the fresh payload.
This file takes those inequalities as inputs. It does not assume that a
code uses the optimal power or that its gates are independent.
-/

noncomputable section

namespace Networks.Parity

def d : ℝ := Real.log 2 / 2

def g (k : ℕ) : ℝ := 2 ^ k

def h : ℝ := 1 / 4

def j (k : ℕ) (p : ℝ) : ℝ := Real.log (1 + g k ^ 2 * p) / 2

def f (p : ℝ) : ℝ := Real.log (1 + h ^ 2 * (1 - p)) / 2

def S (m k : ℕ) : ℝ := 2 * (m : ℝ) * (k : ℝ) * d

def G (k : ℕ) (C : ℝ) : ℝ := (k : ℝ) * d - C

def pStar (k : ℕ) (C : ℝ) : ℝ := (Real.exp (2 * G k C) - 1) / g k ^ 2

def value (m k : ℕ) (C : ℝ) : ℝ := S m k + f (pStar k C)

def weight (m : ℕ) : ℝ := (m : ℝ) / ((m : ℝ) + 5)

/-- The upper bound at a fixed parity power, including the fresh payload. -/
def envelope (m k : ℕ) (C p : ℝ) : ℝ :=
  S m k + f p - weight m * max (G k C - j k p) 0

variable {m k : ℕ} {C p q T δ r R : ℝ}

theorem d_pos : 0 < d := half_pos (Real.log_pos (by norm_num))

theorem g_ge_one (k : ℕ) : 1 ≤ g k := one_le_pow₀ (by norm_num)

theorem g_pos (k : ℕ) : 0 < g k := zero_lt_one.trans_le (g_ge_one k)

theorem j_one (k : ℕ) : (k : ℝ) * d < j k 1 := by
  have h₁ := Real.log_lt_log (g_pos k) (show g k < 1 + g k ^ 2 * 1 by
    nlinarith [g_ge_one k])
  unfold j d
  rw [show Real.log (g k) = (k : ℝ) * Real.log 2 from Real.log_pow 2 k] at h₁
  linarith

theorem j_pStar (k : ℕ) (C : ℝ) : j k (pStar k C) = G k C := by
  unfold j pStar
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 (g_pos k).ne'), add_sub_cancel,
    Real.log_exp]
  ring

theorem pStar_mem (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d) :
    pStar k C ∈ Set.Ico (0 : ℝ) 1 := by
  have hG : 0 ≤ G k C := sub_nonneg.mpr hCd
  have he : 1 ≤ Real.exp (2 * G k C) := by
    simpa using Real.exp_le_exp.mpr (show 0 ≤ 2 * G k C by positivity)
  have he' : Real.exp (2 * G k C) ≤ g k := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (g_pos k), Real.log_exp]
    unfold G d g
    rw [Real.log_pow]
    linarith
  unfold pStar
  exact ⟨div_nonneg (sub_nonneg.mpr he) (sq_nonneg _),
    (div_lt_iff₀ (pow_pos (g_pos k) 2)).mpr (by nlinarith [g_ge_one k])⟩

/-- The supporting line for the natural logarithm, applied to a ratio. -/
private theorem log_diff_le {x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x - y ≤ a * y) : Real.log x - Real.log y ≤ a := by
  rw [← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith

/-- A finite difference version of the lower bound on the parity slope. -/
theorem j_diff (k : ℕ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (q - p) / 4 ≤ j k q - j k p := by
  have hg : 1 ≤ g k ^ 2 := one_le_pow₀ (g_ge_one k)
  have hq₀ := hp.trans hpq
  have hden : 1 + g k ^ 2 * q ≤ 2 * g k ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (g k))]
  have hl := log_diff_le (x := 1 + g k ^ 2 * p) (y := 1 + g k ^ 2 * q)
    (a := -(q - p) / 2) (by positivity) (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hpq)])
  unfold j
  linarith

/-- The possible gain on the weak link is at most one eighth of the loss on J. -/
theorem f_diff (hpq : p ≤ q) (hq : q ≤ 1) : f p - f q ≤ (q - p) / 32 := by
  have hx : 0 < 1 + h ^ 2 * (1 - p) := by unfold h; linarith
  have hy : 0 < 1 + h ^ 2 * (1 - q) := by unfold h; linarith
  have hl := log_diff_le (a := (q - p) / 16) hx hy (by
    unfold h
    linarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hq)])
  unfold f
  linarith

theorem f_strictAnti (hpq : p < q) (hq : q ≤ 1) : f q < f p := by
  unfold f h
  exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith) (by linarith)) (by norm_num)

theorem weight_ge (hm : 2 ≤ m) : (2 : ℝ) / 7 ≤ weight m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold weight
  rw [le_div_iff₀ (by positivity : 0 < (m : ℝ) + 5)]
  linarith

/-- Eliminate both gate dependence and the total coherent-channel deficit.
The nonnegative deficit is needed when J has surplus capacity. -/
theorem eliminate (hδ : 0 ≤ δ) (h3 : r ≤ S m k + j k p - T)
    (h4 : r ≤ S m k - δ) (h6 : (m : ℝ) * (G k C - T) ≤ 5 * δ) :
    r + f p ≤ envelope m k C p := by
  have hbasic : r ≤ S m k := by linarith
  unfold envelope
  rcases le_total (G k C - j k p) 0 with hneg | hpos
  · rw [max_eq_right hneg, mul_zero, sub_zero]
    exact add_le_add_left hbasic _
  rw [max_eq_left hpos]
  have hcost : weight m * (G k C - j k p) ≤ S m k - r := by
    unfold weight
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (m : ℝ) + 5)]
    linarith only [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m : (0 : ℝ) ≤ m), h4, h6]
  linarith

theorem envelope_pStar (m k : ℕ) (C : ℝ) :
    envelope m k C (pStar k C) = value m k C := by
  simp [envelope, j_pStar, value]

/-- Every other power gives a strictly smaller upper bound, including when
the optimum is the endpoint zero. -/
theorem envelope_lt_value (hm : 2 ≤ m) (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hne : p ≠ pStar k C) :
    envelope m k C p < value m k C := by
  have hw : 0 ≤ weight m := (by norm_num : (0 : ℝ) ≤ 2 / 7).trans (weight_ge hm)
  have hs := pStar_mem hC hCd
  unfold envelope value
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hj := j_diff k hp.1 hlt.le hs.2.le
    rw [j_pStar] at hj
    have hg : 0 ≤ G k C - j k p := by linarith
    rw [max_eq_left hg]
    linarith only [hlt, hj, f_diff hlt.le hs.2.le,
      mul_le_mul_of_nonneg_right (weight_ge hm) hg]
  · have hcharge := mul_nonneg hw (le_max_right (G k C - j k p) 0)
    linarith only [hcharge, f_strictAnti hgt hp.2]

theorem envelope_le_value (hm : 2 ≤ m) (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : envelope m k C p ≤ value m k C := by
  by_cases he : p = pStar k C
  · rw [he, envelope_pStar]
  exact (envelope_lt_value hm hC hCd hp he).le

theorem upper_bound (hm : 2 ≤ m) (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (h3 : r ≤ S m k + j k p - T) (h4 : r ≤ S m k - δ)
    (h6 : (m : ℝ) * (G k C - T) ≤ 5 * δ) : r + f p ≤ value m k C :=
  (eliminate hδ h3 h4 h6).trans (envelope_le_value hm hC hCd hp)

theorem upper_bound_sub (hm : 2 ≤ m) (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (h3 : R - f p ≤ S m k + j k p - T) (h4 : R - f p ≤ S m k - δ)
    (h6 : (m : ℝ) * (G k C - T) ≤ 5 * δ) : R ≤ value m k C := by
  simpa only [sub_add_cancel] using upper_bound hm hC hCd hp hδ h3 h4 h6

/-- Strict power slack and strict rate slack on both Gaussian links can
hold simultaneously for an arbitrarily small loss of fresh payload. -/
theorem exists_backoff {ε : ℝ} (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d) (he : 0 < ε) :
    ∃ p q z : ℝ, pStar k C < p ∧ 0 < q ∧ p + q < 1 ∧ G k C < j k p ∧
      0 < z ∧ z < Real.log (1 + h ^ 2 * q) / 2 ∧ f (pStar k C) - ε < z := by
  obtain ⟨hs, hs'⟩ := pStar_mem hC hCd
  obtain ⟨t, hst, ht⟩ := exists_between
    (lt_min hs' (show pStar k C < pStar k C + ε by linarith))
  obtain ⟨ht₁, htε⟩ := lt_min_iff.mp ht
  obtain ⟨p, hsp, hpt⟩ := exists_between hst
  have hj := j_diff k hs hsp.le (hpt.trans ht₁).le
  rw [j_pStar] at hj
  have hft : 0 < f t := by
    unfold f h
    exact half_pos (Real.log_pos (by linarith))
  have hz : max 0 (f (pStar k C) - ε) < f t :=
    max_lt hft (by linarith [f_diff hst.le ht₁.le])
  obtain ⟨z, hz₀, hz₁⟩ := exists_between hz
  exact ⟨p, 1 - t, z, hsp, by linarith, by linarith, by linarith,
    (max_lt_iff.mp hz₀).1, hz₁, (max_lt_iff.mp hz₀).2⟩

theorem lower_alloc {ε : ℝ} (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d) (he : 0 < ε) :
    ∃ p z : ℝ, 0 < p ∧ p < 1 ∧ G k C < j k p ∧ 0 ≤ z ∧ z < f p ∧
      f (pStar k C) - ε ≤ z := by
  obtain ⟨p, q, z, hsp, hq, hpq, hj, hz, hz', hze⟩ := exists_backoff hC hCd he
  have hf := f_strictAnti (show p < 1 - q by linarith) (by linarith)
  unfold f at hf
  rw [sub_sub_cancel] at hf
  exact ⟨p, z, (pStar_mem hC hCd).1.trans_lt hsp, by linarith, hj, hz.le,
    hz'.trans hf, hze.le⟩

/-- The relaxation defined by the three scalar inequalities at fixed power.
Here `R` includes the fresh payload. -/
def feasible (m k : ℕ) (C p R : ℝ) : Prop :=
  ∃ T δ : ℝ, 0 ≤ T ∧ 0 ≤ δ ∧
    R - f p ≤ S m k + j k p - T ∧ R - f p ≤ S m k - δ ∧
    (m : ℝ) * (G k C - T) ≤ 5 * δ

/-- Elimination loses nothing at any nonnegative power. The witnesses
certify sharpness of the scalar relaxation, independently of coding. -/
theorem feasible_iff (hp : 0 ≤ p) :
    feasible m k C p R ↔ R ≤ envelope m k C p := by
  constructor
  · rintro ⟨T, δ, _, hδ, h3, h4, h6⟩
    simpa only [sub_add_cancel] using eliminate hδ h3 h4 h6
  intro hR
  let D := max (G k C - j k p) 0
  let b := weight m * D
  have hb : 0 ≤ b := mul_nonneg (by unfold weight; positivity) (le_max_right _ _)
  have hj : 0 ≤ j k p := by
    unfold j
    exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)
  have hmul : b * ((m : ℝ) + 5) = m * D := by
    unfold b weight
    rw [mul_right_comm, div_mul_cancel₀ _ (by positivity : (m : ℝ) + 5 ≠ 0)]
  have hD : G k C - j k p ≤ D := le_max_left _ _
  change R ≤ S m k + f p - b at hR
  refine ⟨j k p + b, b, add_nonneg hj hb, hb, by linarith, by linarith, ?_⟩
  linarith only [hmul, mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The three bounds permit precisely the rates up to the displayed value
when the power can vary. -/
theorem feasible_some_power_iff (hm : 2 ≤ m) (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d) :
    (∃ p ∈ Set.Icc (0 : ℝ) 1, feasible m k C p R) ↔ R ≤ value m k C := by
  constructor
  · rintro ⟨p, hp, hR⟩
    exact ((feasible_iff hp.1).mp hR).trans (envelope_le_value hm hC hCd hp)
  intro hR
  obtain ⟨hs, hs'⟩ := pStar_mem hC hCd
  refine ⟨pStar k C, ⟨hs, hs'.le⟩, (feasible_iff hs).mpr ?_⟩
  rwa [envelope_pStar]

/-- Capacity sandwich. The lower input concerns only allocations with
strict power and rate slack. The upper input permits a different power
for each accuracy. The two operational inputs must be supplied separately. -/
theorem capacity_eq {cap : ℝ} (hm : 2 ≤ m) (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d)
    (lower : ∀ p q z : ℝ, 0 < p → 0 < q → p + q < 1 → G k C < j k p →
      0 < z → z < Real.log (1 + h ^ 2 * q) / 2 → S m k + z ≤ cap)
    (upper : ∀ ε : ℝ, 0 < ε → ∃ p ∈ Set.Icc (0 : ℝ) 1, feasible m k C p (cap - ε)) :
    cap = value m k C := by
  apply le_antisymm
  · by_contra! hlt
    have hu := upper ((cap - value m k C) / 2) (by linarith)
    linarith [(feasible_some_power_iff hm hC hCd).mp hu]
  · by_contra! hlt
    obtain ⟨p, q, z, hp, hq, hpq, hj, hz, hz', hze⟩ :=
      exists_backoff (ε := value m k C - cap) hC hCd (by linarith)
    have hl := lower p q z ((pStar_mem hC hCd).1.trans_lt hp) hq hpq hj hz hz'
    unfold value at hze
    linarith

end Networks.Parity

#print axioms Networks.Parity.upper_bound_sub
#print axioms Networks.Parity.lower_alloc
#print axioms Networks.Parity.envelope_lt_value
#print axioms Networks.Parity.feasible_some_power_iff
#print axioms Networks.Parity.capacity_eq
